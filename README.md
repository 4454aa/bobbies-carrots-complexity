# Bobbies Carrots 复杂性研究

游戏本体：[Bobbies-Carrots](https://github.com/4454aa/Bobbies-Carrots)（独立仓库）。

一次方向输入由各兔子依次结算，传送带的连锁移动仍算同一次输入。周期轮构造利用最小公倍数；阶乘构造通过数据带、数值与哨兵守卫、主控制器遍历排列。线性规模棋盘上的最短解呈超指数增长：若以棋盘面积 $A$ 衡量输入规模，则该关卡族的最短通关步数为 $A^{\Theta(A)}$。

## 证明与演示

- [步数构造小册子](paper/小棋盘，长解法.pdf)
- [游戏规则与关卡设计](paper/rules/Bobbies%20Carrots_规则与关卡设计.pdf)
- [阶乘构造交互演示](demo/index.html)，可导出实际棋盘 JSON。
- 两份手册的 TeX 源码及必要素材均在 `paper/`。

## Lean 形式化

以实际串行方向输入为规则，证明完整紧凑 A 构造的最短通关步数，不再预设抽象交换、比较或哨兵动作的正确性。

| 定理 | 内容 |
|---|---|
| `exact_actual_shortest` | 对任意 s ≥ 4，存在真实通关方向词，长度等于 `optimum (s-1)`；任何通关方向词至少具有该长度。 |
| `actual_area_growth` | 对任意 s ≥ 5601，令 A 为 `area (s-1)`，真实最短通关长度介于 A^(A/5600) 与 A^(A+2) 之间。 |
| `actual_swap_plan_atom` | 邻接交换在实际串行规则的三个活动位置成立；与比较、哨兵和普通移动原子组合完成端到端证明。 |
| `shortest2` 至 `shortest6` | 原有限规模棋盘的精确最短性，分别为 36、578、2634、13686、82874 次方向输入。 |

原模型实现本构造涉及的墙、地板、目标、地刺、传送带、红钮与直门，包括单格占用、离门旋转、红钮反转、传送带循环整轮回滚。

唯一显式 `sorry` 位于 `lean/Bobbies/Permutation.lean:35`，是外部 Cool-lex 排列循环引理 `external_coollex_cycle`。两条任意规模主定理依赖此引理；真实交换、比较和哨兵等内部规则桥接没有新增 `sorry`。

使用 Lean 4.19.0，仅依赖标准库。

```
cd lean
lake build
lake env lean Audit.lean
```

也可使用 `python verify_sequential.py` 逐模块、单线程核验。全量入口与审计已在 Lean 4.19.0 中完成逐模块内核编译；运行 `Audit.lean` 可复核定理对公理的依赖。

## 复现原研究地图

```
node demo/复现/验证.js
node demo/复现/步数公式.js 14 15 20
node demo/复现/导出.js 15
node demo/复现/构建.js
```

小参数完整复验；n=15 的精确计步公式为 150,841,094,979,566 次输入。数据生成脚本位于 `lean/`，冻结规则副本与现用布局位于 `demo/复现/`。

参考文献及素材见小册子。游戏为非官方扩展，原素材权利归相应权利人。
