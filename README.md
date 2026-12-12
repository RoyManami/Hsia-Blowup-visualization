# Blowing up P¹ over Z₍ₚ₎

An interactive visualisation of the sequence of blow-ups from L.-C. Hsia, *A weak Néron model with applications to p-adic dynamical systems*, Compositio Math. 100 (1996), §3.2.

**Input:** a rational function f(z) ∈ Q(z), a prime p and a maximum number of stages N.

**What the app does:**
1. It starts from X₀ = P¹ over Z₍ₚ₎.
2. It blows up closed points of the special fibre until φ extends to a morphism (X₁)ˢᵐ → (X₀)ˢᵐ.
3. It then tests φ₁ : (X₁)ˢᵐ ⇢ (X₁)ˢᵐ, and so on.
4. It stops at the first X_k for which φ_k is a morphism of smooth loci (Hsia's stop rule), or after X_N.

Every individual point blow-up can be stepped through and is drawn as a Mumford-style picture of the arithmetic surface.

**Live app:** https://roymanami.github.io/Hsia-Blowup-visualization/

## Credits

Built by [Joe Silverman](https://www.math.brown.edu/johsilve/) (Brown University) and [Manami Roy](https://math.lafayette.edu/people/manami-roy/) (Lafayette College) at [ICERM](https://icerm.brown.edu/), during the Hot Topics workshop [AI-assisted coding for Mathematical Exploration](https://icerm.brown.edu/program/hot_topics_workshop/htw-26-aia) (December 11–13, 2026).

## Mathematical conventions

- Closed points of any degree d over F_p are blown up. The exceptional curve is a P¹ over F_{p^d}, drawn with d strands. Internally, components are Frobenius orbits of discs D(a, |p|^r), with a in Q_p^ur written in Teichmüller digits.
- Each stage is a minimal sequence of blow-ups at reduced closed points. The models therefore stay regular with reduced, normal-crossings special fibre, and no smoothening is needed.
- Morphism test: φ is a morphism (X_S)ˢᵐ → (X_T)ˢᵐ if and only if, for every free residue class (smooth closed point) at every vertex v, two conditions hold:
  - the class is not a bad direction of φ at v, and
  - its image direction at φ(v) is free in T (when φ(v) ∈ T), or does not point toward T (when φ(v) ∉ T).
- Arithmetic is exact. Coefficients are in Q, residue fields have at most 65536 elements, and Teichmüller lifts are computed to precision p⁴⁰.
- The side panel lists the rational fixed points with their multipliers, which gives the Theorem 3.1 / Prop. 4.1 obstruction.

## Running

The app is plain HTML, CSS and JavaScript with WebGL. It has no build step and no dependencies. Open `index.html` directly, or serve the folder (for example with GitHub Pages).

URL parameters: `?f=(z^3-z)/p&p=3&N=4&step=10`.
