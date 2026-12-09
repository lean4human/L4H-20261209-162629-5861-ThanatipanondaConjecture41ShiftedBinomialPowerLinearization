# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Thanatipanonda’s Conjecture 4.1 on shifted binomial power linearization

## Original statement

    Prove that for every $d,k\ge 0$ there is a single family of integers $S_d(k,j,i)$ that works for all positive integers $r$. The coefficients start at $a^{(1)}_{d,k,k}=1$ and $a^{(1)}_{d,k,j}=0$ for $j\ne k$. For every $r\ge 1$ and $j\ge 0$ they satisfy
    
    $$
    a^{(r+1)}_{d,k,j}=\sum_{i=0}^{rk} S_d(k,j,i)\,a^{(r)}_{d,k,i}
    $$
    
    With these coefficients, for every $r\ge 1$ and $n\ge 0$ prove
    
    $$
    B_{d,k}(n)^r=\sum_{j=0}^{rk}a^{(r)}_{d,k,j}\,B_{d,j}(n)
    $$
    
    The finite-support bounds in the formal target are $S_d(k,j,i)=0$ for $j>i+k$ and $a^{(r)}_{d,k,j}=0$ for $j>rk$.

## Source or original work

    Thotsaporn “Aek” Thanatipanonda, Beyond Zudilin’s Conjectured q-analog of Schmidt’s problem, arXiv:1403.4962v1, 19 March 2014. §4, Conjecture 4.1, printed p. 6 (PDF page 6).

## Definitions and assumptions

    Take $d,k,n,i,j$ in $\mathbb{N}=\{0,1,2,\ldots\}$. For a fixed $d$ write $B_{d,j}(n)=\binom{n+dj}{j}$. All coefficients and both identities are over $\mathbb{Z}$.
