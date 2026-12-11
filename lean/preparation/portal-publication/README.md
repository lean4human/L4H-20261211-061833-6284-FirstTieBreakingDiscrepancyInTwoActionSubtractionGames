# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first tie-breaking discrepancy in two-action subtraction games

## Original statement

    For every pair of positive integers $s_2,s_1$ with $s_2<s_1<2s_2$, suppose that $\frac{s_1}{s_2}\ne\frac{k+1}{k}$ for every positive integer $k$. The conjecture asserts that there is a positive integer $n$ satisfying
    $$
    \frac{n+1}{n}>\frac{s_1}{s_2}>\frac{n+2}{n+1}
    $$
    such that the least heap size at which the ordered payoff pairs for $\mathrm{FvF}$ and $\mathrm{AvA}$ differ is
    $$
    h=(n+2)s_2+ns_1.
    $$
    Thus $o_{\mathrm{FvF}}(h)\ne o_{\mathrm{AvA}}(h)$, and $o_{\mathrm{FvF}}(m)=o_{\mathrm{AvA}}(m)$ for every $m\in\mathbb{N}_0$ with $m<h$.

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, and Divya Murali. Tie-breaking in self interest cumulative subtraction games. Second arXiv version, 2026. Section Four, page ten, Conjecture Twelve and equation five, with the note on page eleven. The outcome function is given in Definition Two on pages four and five.

## Definitions and assumptions

    Two players alternate removing tokens from a single heap. The allowed removals form the set $S=\{s_2,s_1\}$. A move of size $s\in S$ is legal at heap size $t\in\mathbb{N}_0$ when $s\le t$. Each player keeps the tokens they remove and maximizes their own total by backward induction.
    
    The pure subgame-perfect equilibrium payoff pair $o_X(t)$ records the additional totals from heap $t$ for the player to move and the other player, in that order. The convention $X=\mathrm{FvF}$ means both players break ties by maximizing the other player's total. The convention $X=\mathrm{AvA}$ means both break ties by minimizing it. If no move is legal, the pair is $(0,0)$. For a legal move $s$, if $o_X(t-s)=(a,b)$, the candidate pair at $t$ is $(s+b,a)$ because the players exchange roles. Choose a candidate with the largest first coordinate and then apply the tie-breaking convention to its second coordinate.
