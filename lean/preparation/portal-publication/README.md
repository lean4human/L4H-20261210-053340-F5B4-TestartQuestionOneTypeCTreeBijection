# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Testart’s Question 1 on a type-C poly-Bernoulli bijection from increasing trees

## Original statement

    For positive integers $a,b$, put $N=a+b-1$ and write $[m]=\{1,\ldots,m\}$, with $[0]=\varnothing$. Let $\mathcal T_{a,b}$ be the set of non-plane rooted increasing trees on the distinct labels $0,\ldots,N$. The root is $0$, each parent has a smaller label than its child, the internal labels are exactly $0,\ldots,a-1$, and the leaf labels are exactly $a,\ldots,N$. Let $\mathcal P_{a,b}$ be the set of permutations $\pi$ of $[N]$ with strict excedance set $\{i\in[N]:i<\pi(i)\}=[b-1]$. Fixed points are allowed. Bényi and Hajnal’s Theorem 12(ii) counts this permutation family by the type-C poly-Bernoulli number $C_{a,b-1}$.
    
    For a permutation $\sigma$ of $[N]$, define
    $$
    (D_N\sigma)(i)=
    \begin{cases}
    N+1-\sigma(N-i),&1\le i<N,\\
    N+1-\sigma(N),&i=N.
    \end{cases}
    $$
    
    Define $F$ on increasing trees on these labels by deleting $0$, then traversing each component in root-first depth-first order, visiting the children of each vertex in decreasing order of their labels. Each component word gives a directed cycle that sends each letter to the next and the last back to the first. Let $\sigma$ be the permutation given by those cycles and set $F(t)=D_N\sigma$.
    
    Define $H$ on permutations of $[N]$ by applying $D_N$, then writing each resulting directed cycle starting at its minimum and following the permutation. Restore the root $0$, attach each cycle minimum to it, and give each later letter as parent the rightmost earlier letter in the same word that is smaller than it. Keep only the resulting parent assignments. Both operations include singleton cycles.
    
    Prove that for every $a,b\ge 1$ these operations restrict to inverse bijections $F\colon\mathcal T_{a,b}\to\mathcal P_{a,b}$ and $H\colon\mathcal P_{a,b}\to\mathcal T_{a,b}$. In particular, prove both landings and the identities $H(F(t))=t$ for all $t\in\mathcal T_{a,b}$ and $F(H(\pi))=\pi$ for all $\pi\in\mathcal P_{a,b}$. This gives a tree-side bijection in Testart’s Question 1.

## Source or original work

    Benjamin Testart, On minimal pattern-containing inversion sequences, arXiv:2602.12130v2 (27 February 2026). §7, Question 1, printed p. 17, the tree alternative. The definition of the tree family and the existing inversion-sequence/tree correspondence are in §6, pp. 14 and 16.

## Definitions and assumptions

    $a$ and $b$ are positive integers. The tree has no ordering on its children. Strict excedances are positions $i$ with $\pi(i)>i$.
