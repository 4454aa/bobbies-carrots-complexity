/* Independent evaluator for the tiles used on the exported research boards. */
const movement = {U:[0,-1], D:[0,1], L:[-1,0], R:[1,0]};
const conveyors = {'^':'U', v:'D', '<':'L', '>':'R'};
const rotated = {'|':'-', '-':'|', R:'r', r:'R'};

function physical(raw) {
  const {map, order} = raw;
  const width = map[0]?.length;
  if (raw.movement !== 'serial' || raw.goal !== 'cover' || !width ||
      map.some(row => row.length !== width || /[^.# @oX<>^v|Rr-]/.test(row))) {
    throw Error('This evaluator supports only the research tile set and serial cover rules.');
  }
  const height = map.length;
  const grid = map.join('');
  const starts = [...grid.matchAll(/@/g)].map(item => item.index);
  const goals = [...grid.matchAll(/o/g)].map(item => item.index);
  const gates = [...grid.matchAll(/[-|]/g)].map(item => item.index);
  if (gates.length > 30 || !goals.length || starts.length < goals.length ||
      (order && (order.length !== starts.length || new Set(order).size !== starts.length ||
        order.some(index => !Number.isInteger(index) || index < 0 || index >= starts.length)))) {
    throw Error('Unexpected shape of research board.');
  }

  const gateIndex=new Map(gates.map((cell,index)=>[cell,index]));
  const allGates=(1<<gates.length)-1;
  const start = {p:order ? order.map(index => starts[index]) : starts, red:false, turn:0};
  function tile(state, position) {
    const initial = grid[position];
    const gate=gateIndex.get(position);
    if (gate!==undefined) return state.turn&(1<<gate) ? rotated[initial] : initial;
    if (initial === 'R' || initial === 'r') return state.red ? rotated[initial] : initial;
    return initial === '@' ? ' ' : initial;
  }
  function status(state) {
    if (state.p.filter(position => position >= 0).length < goals.length) return 'lost';
    return goals.every(position => state.p.includes(position)) ? 'won' : 'playing';
  }
  function allows(tile, direction) {
    return tile === '|' ? 'UD'.includes(direction) : tile === '-' ? 'LR'.includes(direction) : true;
  }
  function step(current, direction) {
    if (!movement[direction] || status(current) !== 'playing') return {s:current, loop:false};
    const state = {...current, p:[...current.p]};
    let living = state.p.filter(position => position >= 0).length;
    for (let rabbit = 0; rabbit < state.p.length && living >= goals.length; rabbit++) {
      if (state.p[rabbit] < 0) continue;
      let intent = direction;
      // Others are stationary throughout this rabbit's serial phase.
      const seen = new Set();
      while (intent) {
        const from = state.p[rabbit];
        const [dx,dy] = movement[intent];
        const x = from % width + dx;
        const y = Math.floor(from / width) + dy;
        if (x < 0 || x >= width || y < 0 || y >= height) break;
        const to = y * width + x;
        const source = tile(state,from);
        const destination = tile(state,to);
        if ('.#'.includes(destination) || state.p.includes(to) ||
            !allows(source,intent) || !allows(destination,intent)) break;
        const key = from + ':' + intent + ':' + Number(state.red) + Number(state.turn);
        if (seen.has(key)) return {s:current, loop:true};
        seen.add(key);
        const gate=gateIndex.get(from);
        if (gate!==undefined) state.turn^=1<<gate;
        if (destination === 'X') {
          state.p[rabbit] = -1;
          living--;
          break;
        }
        state.p[rabbit] = to;
        if (destination === 'R') {
          state.red = !state.red;
          state.turn ^= allGates;
        }
        intent = conveyors[destination];
      }
    }
    return {s:state, loop:false};
  }
  return {width,height,grid,goals,start,tile,status,step};
}
if (typeof module !== 'undefined') module.exports = physical;
