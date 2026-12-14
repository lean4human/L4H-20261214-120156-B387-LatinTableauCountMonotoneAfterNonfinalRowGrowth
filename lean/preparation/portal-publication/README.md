# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Daugherty et al. Conjecture 6.1 on Latin tableau counts after adding a cell to a nonfinal row

## Original statement

    Let $\lambda$ and $\mu$ be wide partitions with the same number $\ell$ of parts. Suppose there is an index $i$ with $1\le i<\ell$ such that $\lambda_i=\mu_i+1$ and $\lambda_j=\mu_j$ for every $1\le j\le\ell$ with $j\ne i$. Prove the inequality below.
    
    $$\operatorname{LT}(\lambda)\ge\operatorname{LT}(\mu).$$

## Source or original work

    Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes, and Storey Peacock, Counting and Constructing Latin Tableaux, arXiv:2610.29291v1 (21 October 2026). Section 6, Conjecture 6.1, printed page and PDF page 12.

## Definitions and assumptions

    A partition is a finite weakly decreasing sequence of positive integers. Its diagram has left-aligned rows, with row $r$ of length $\rho_r$ for a partition $\rho$. For a positive integer $s$, the conjugate part $\rho^{\prime}_s=\#\{r:\rho_r\ge s\}$ counts the rows of length at least $s$.
    
    A partition is wide if every subpartition $\nu$ obtained by deleting rows, including the original partition, dominates its conjugate. This means $\sum_{r=1}^{k}\nu_r\ge\sum_{s=1}^{k}\nu^{\prime}_s$ for each $1\le k\le\ell(\nu)$.
    
    $\operatorname{LT}(\rho)$ counts the Latin tableaux of shape $\rho$ and type $\rho^{\prime}$. Each tableau fills the fixed cells with integers, with distinct entries in every row and every column. Each positive symbol $s$ occurs exactly $\rho^{\prime}_s$ times, and each nonpositive integer occurs zero times. The count includes every distinct filling of the fixed cells.
