# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sedlák–Reitzner–Chiribella–Ziman conjecture on maximal measurement-induced robustness of one-step testers

## Original statement

    For every pair of positive input and output dimensions $d_0,d_1$, is the maximum of the incompatibility robustness $R_{\mathrm t}(A,B)$ over finite-outcome one-step tester pairs with a common normalization state equal to
    $$
    c(d_0,d_1)=\frac12\left(1-\frac1{\sqrt{d_0d_1}}\right)?
    $$
    The conjecture asserts the upper bound $R_{\mathrm t}(A,B)\le c(d_0,d_1)$ for every such pair, and equality for the computational and Fourier tester pair in (H5).

## Source or original work

    Michal Sedlák, Daniel Reitzner, Giulio Chiribella and Mário Ziman, Incompatible measurements on quantum causal networks, Phys. Rev. A 93, 052323 (2016), DOI 10.1103/PhysRevA.93.052323. arXiv:1511.00976v2 (15 March 2017). Appendix H, p. 20, immediately after (H7). “We conjecture that the r.h.s. is the maximum amount of measurement-induced incompatibility that can be observed for a process with $d_0$-dimensional input space and $d_1$-dimensional output space.”

## Definitions and assumptions

    Let $A=(A_j)_{j=1}^p$ and $B=(B_k)_{k=1}^q$ have arbitrary positive finite outcome counts $p,q$. Each effect is positive semidefinite on $\mathbb C^{d_1}\otimes\mathbb C^{d_0}$, and
    $$
    \sum_j A_j=\sum_k B_k=I_{d_1}\otimes\rho
    $$
    for a common input density matrix $\rho$ of trace one, possibly singular.
    
    In Definitions 6, 8 and 9, $R_{\mathrm t}(A,B)$ is the minimum weight $\lambda\in[0,1]$ for which there exist separate noise testers $E=(E_j)$ and $F=(F_k)$ and a joint tester $C=(C_{jk})$ satisfying
    $$
    \sum_k C_{jk}=(1-\lambda)A_j+\lambda E_j,\qquad
    \sum_j C_{jk}=(1-\lambda)B_k+\lambda F_k.
    $$
    Each of $E,F,C$ is a tester on the same input and output spaces with a normalization state of its own. The feasible weights form a nonempty compact set in these finite dimensions, so their infimum equals the minimum.
    
    For the proposed attaining pair, write $D=d_0d_1$, use a computational basis $(|j\rangle)_{j=0}^{D-1}$ of the joint space, and put
    $$
    |e_k\rangle=\frac1{\sqrt D}\sum_{j=0}^{D-1}\exp(2\pi i jk/D)|j\rangle,\qquad
    A_j=\frac1{d_0}|j\rangle\langle j|,\qquad B_k=\frac1{d_0}|e_k\rangle\langle e_k|.
    $$
    This pair has common normalization $\rho=I_{d_0}/d_0$.
