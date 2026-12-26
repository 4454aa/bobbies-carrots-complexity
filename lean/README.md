# Bobbies Carrots 复杂性证明（Lean 4.19.0）

本目录是与游戏本体分离的 Lean 证明源码。形式化从多兔串行移动的原始棋盘规则出发，对任意规模的构造关卡验证实体方向输入，不再以抽象交换、比较或哨兵动作作为假设。

## 核心结果

- `Bobbies.exact_actual_shortest`：对任意 `s ≥ 4`，存在真实通关方向词，其长度等于 `optimum (s-1)`；任何真实通关方向词至少具有该长度。
- `Bobbies.actual_area_growth`：对任意 `s ≥ 5601`，设 `A = area (s-1)`，存在最短真实通关词，且长度介于 `A^(A/5600)` 与 `A^(A+2)`；所有真实通关词满足该下界。
- `Bobbies.actual_swap_plan_atom`：真实交换原子在三个调用位置成立，不依赖 `sorryAx`。比较、哨兵及平移原子此前已闭合。
- 有限构造例子 n=2,3,4,5,6 的精确最短性证明全部保留并独立编译通过。

唯一显式 `sorry` 位于 `Bobbies/Permutation.lean:35`，外部排列枚举引理 `external_coollex_cycle`。两条核心结果依赖该外部引理，其余物理规则桥接并无额外假设。

## 编译

安装 Lean 4.19.0 后，在本目录执行：

```bash
lake build
lake env lean Audit.lean
```

有限例子核验已分为五个独立模块，减少单次编译的内存峰值；各项定理和原数据均未改变。机器内存有限时，可使用 `python verify_sequential.py` 逐模块、单线程重新编译整个入口与审计，输出目录自动独立创建。该脚本使用 PATH 中的 Lean，不下载安装程序。
