# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Eliasson Nondegeneracy for a Bi-Hamiltonian Characteristic Map

## Original statement

    Can the characteristic map $\Phi$ of such a compatible symplectic pair have an Eliasson-nondegenerate critical point? The question asks for existence in some positive number $n$ of degrees of freedom.

## Source or original work

    Alexey V. Bolsinov, Andrey Yu. Konyaev, and Vladimir S. Matveev. Research problems on relations of Integrable Systems, Liouville Foliations, and Nijenhuis Geometry. arXiv:2611.39065v1, 28 November 2026. Section 12, Problem 75, PDF page 71. The setup starts on PDF page 70.

## Definitions and assumptions

    Let $n\geq 1$. Let $M$ be a smooth real manifold of dimension $2n$ with two distinct symplectic forms $\omega_0$ and $\omega_1$. Compatibility means that every constant real linear combination of the inverse Poisson tensors is Poisson. Set $P=\omega_0^{-1}\omega_1$. Define the reduced characteristic coefficients by
    $$
    \det(t\,\mathrm{Id}-P_x)=\bigl(t^n-\sigma_1(x)t^{n-1}-\cdots-\sigma_n(x)\bigr)^2.
    $$
    The characteristic map is $\Phi=(\sigma_1,\ldots,\sigma_n)\colon M\to\mathbb R^n$. Regard it as a momentum map for $\omega_0$, with pairwise Poisson-commuting components and full differential rank almost everywhere.
    
    For a critical point $x$, put $K=\ker d\Phi_x$, $r=\operatorname{rank}d\Phi_x<n$ and $m=n-r$. The transverse symplectic space is $K/(K\cap K^{\perp_{\omega_0}})$. Eliasson nondegeneracy means that the Hessians at $x$ of the real linear combinations of the components with vanishing differential, taken on this quotient, span a Williamson Cartan subalgebra under the identification of quadratic forms with linear Hamiltonian endomorphisms. Equivalently they have a basis with the quadratic forms below in symplectic coordinates on the quotient. Each elliptic block uses one coordinate pair, each hyperbolic block uses one, and each focus-focus block uses two. With $e$ elliptic, $h$ hyperbolic and $f$ focus-focus blocks, $e+h+2f=m$.
    $$
    \frac{q^2+p^2}{2},\qquad qp,\qquad
    \bigl(q_1p_1+q_2p_2,\;q_1p_2-q_2p_1\bigr).
    $$
