# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Nonunital equality in Kopel’s entanglement-breaking norm bound

## Original statement

    Kopel asks whether the bound in Theorem One can be attained with a nonzero Bloch translation in dimensions at least three.
    
    For every integer $d\ge 3$ and every normalized Bloch basis described below, does there exist an entanglement-breaking channel on $M_d(\mathbb C)$ whose Bloch data $(A,c)$ in that basis satisfy $c\ne 0$ and
    $$
    \lVert A\rVert_*^2+\frac{d(d-1)}{2}\lVert c\rVert_2^2=(d-1)^2?
    $$

## Source or original work

    Eran Kopel, A sharp norm inequality for entanglement-breaking channels, arXiv version 2609.27906v1, 2026. DOI 10.48550/arXiv.2609.27906. The second open question in Section Eight appears on page five. See also the last paragraph of Section Four on page three.

## Definitions and assumptions

    The Bloch basis consists of $d^2-1$ traceless Hermitian matrices $\lambda_i\in M_d(\mathbb C)$ with $\operatorname{Tr}(\lambda_i\lambda_j)=2\delta_{ij}$. A state with Bloch vector $r$ has the form $\rho=I/d+\frac12\sum_i r_i\lambda_i$, where $I$ is the identity matrix.
    
    A complex-linear map $\Phi$ from $M_d(\mathbb C)$ to itself is entanglement breaking if and only if it admits a finite Holevo representation
    $$
    \Phi(X)=\sum_a\operatorname{Tr}(E_aX)\sigma_a\qquad(X\in M_d(\mathbb C)),
    $$
    where $\sum_a E_a=I$ and, for every $a$, $E_a\succeq 0$, $\sigma_a\succeq 0$, and $\operatorname{Tr}(\sigma_a)=1$.
    
    The affine action on Bloch vectors is $r\mapsto Ar+c$, with a real matrix $A$ and a real vector $c$ given by
    $$
    A_{ij}=\tfrac12\operatorname{Re}\operatorname{Tr}\!\bigl(\lambda_i\Phi(\lambda_j)\bigr),
    \qquad
    c_i=\operatorname{Re}\operatorname{Tr}\!\bigl(\lambda_i\Phi(I/d)\bigr).
    $$
    The nuclear norm $\lVert A\rVert_*$ is the sum of the singular values of $A$, and $\lVert c\rVert_2^2=\sum_i c_i^2$.
