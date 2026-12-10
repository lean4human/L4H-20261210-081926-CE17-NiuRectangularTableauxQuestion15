# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Niu's Question 15 on first descents in rectangular standard Young tableaux

## Original statement

    Prove that for every fixed $K\ge 2$ and every integer $r\ge 0$,
    
    $$\lim_{n\to\infty}\Pr(D_n\ge r)=\frac{\binom{r+K-1}{K-1}}{K^r},\qquad \lim_{n\to\infty}\Pr(D_n=r)=p_K(r)=\frac{r\binom{r+K-1}{K-2}}{K^{r+1}}.$$
    
    The point masses satisfy $\sum_{r=0}^{\infty}p_K(r)=1$. Show also that for each fixed $K\ge 2$,
    
    $$\lim_{n\to\infty}\Pr\bigl(T(2,1)\text{ is odd}\bigr)=\left(\frac{K}{K+1}\right)^K.$$

## Source or original work

    Tong Niu. The First Descent in a Standard Young Tableau of Shape (n, n, n). arXiv:2610.03038v1 (2 October 2026). DOI 10.48550/arXiv.2610.03038. Section 7, Question 15, printed and PDF p. 11.

## Definitions and assumptions

    Fix an integer $K\ge 2$. For each integer $n\ge 1$, choose $T$ uniformly from the standard Young tableaux of shape $(n^K)$, with $K$ rows of length $n$. Such a tableau uses each of $1,\ldots,Kn$ once and increases strictly along rows and down columns. Rows and columns are numbered starting at $1$. The first descent is $D_n=T(2,1)-1$.
