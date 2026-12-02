# Minimal order of the A202883 board-count recurrence

The theorem `A202883.eventual_shift_independence` states that five consecutive shifts of the board count are linearly independent over the rationals on every infinite tail. Together with the order-five recurrence in `A202883.lean`, this proves exact minimality. The proof starts with the definition that counts all legal two-column boards.

For any fixed coefficients, the corresponding linear combination of shifted counts satisfies the same recurrence. Its trailing coefficient is 36, so a vanishing tail propagates back to height zero. Five consecutive zero values then give five linear equations in the coefficients. Their entries are determined by the first nine board counts. Lean solves this rational system and checks that its only solution is zero.

在这个目录运行 `lake build` 即可检查。这里使用 Lean 4.33.1 的标准库。主定理允许舍弃任意多个初始高度，也允许所有有理系数。它排除了每一种低于五阶的最终齐次常系数线性递推。
