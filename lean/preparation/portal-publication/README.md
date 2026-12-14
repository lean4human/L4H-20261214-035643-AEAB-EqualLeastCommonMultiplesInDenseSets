# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Erdős Problem 536 on equal least common multiples in dense sets

## Original statement

    Does every fixed positive density force a triple of distinct integers with equal pairwise least common multiples? More precisely, for every real $\varepsilon>0$, does there exist a nonnegative integer $N_0$ such that, whenever $N>N_0$, every set $A\subseteq\{1,\ldots,N\}$ with $|A|\ge \varepsilon N$ contains three distinct elements $a,b,c$ satisfying the following equality?
    $$
    \operatorname{lcm}(a,b)=\operatorname{lcm}(b,c)=\operatorname{lcm}(a,c)
    $$

## Source or original work

    Paul Erdős, On a problem in elementary number theory and a combinatorial problem, Mathematics of Computation 18 (1964), pp. 644–646. Final mathematical paragraph on p. 646.

## Definitions and assumptions

    Here $N$ is a positive integer, $|A|$ is the number of elements of $A$, and $\operatorname{lcm}$ denotes the least common multiple. The threshold $N_0$ may depend on $\varepsilon$.

## Source attribution

Authors: Paul Erdős

Location: Printed p. 646, final mathematical paragraph, on triples with equal pairwise least common multiples.

Paul Erdős posed the three-element question in 1964 and restated it in 1970, 1973, and at West Coast Number Theory in 1991. The Formal Conjectures Authors transcribed the three-element statement into Lean.

Previous manuscript commit: `e9ed9aa95068ef3fe6b0fb4c7d1a780b5fe481c4`

## 中文题名

稠密整数集中两两最小公倍数相等的三元组（Erdős 第 536 题）

## 中文题面

任意固定的正密度是否足以保证集合中存在三个互不相同的整数，它们两两的最小公倍数都相等？具体来说，对每个实数 $\varepsilon>0$，是否存在非负整数 $N_0$，使得当 $N>N_0$ 时，每个满足 $|A|\ge \varepsilon N$ 的集合 $A\subseteq\{1,\ldots,N\}$ 都含有三个互不相同的元素 $a,b,c$，使下列等式成立？
$$
\operatorname{lcm}(a,b)=\operatorname{lcm}(b,c)=\operatorname{lcm}(a,c)
$$

## 中文假设

其中 $N$ 是正整数，$|A|$ 是 $A$ 的元素个数，$\operatorname{lcm}$ 表示最小公倍数。阈值 $N_0$ 可以依赖于 $\varepsilon$。

## 中文来源说明

Paul Erdős，〈数论中的一个问题与一个组合问题〉，《Mathematics of Computation》第 18 卷（1964），第 644–646 页。原问见印本第 646 页最后一个数学段落。
