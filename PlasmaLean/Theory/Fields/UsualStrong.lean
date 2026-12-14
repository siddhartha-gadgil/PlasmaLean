/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.StrongToWeak
public import PlasmaLean.Theory.Fields.FormFluxSurfacePeriods

/-!
# The usual strong quasisymmetry condition (paper, before eq. [sq] and Corollary [noqa])

In the coordinate-free description of strong quasisymmetry, a generator `u` with `B × u = ∇ψ`
and `div u = 0` must also preserve the one-form `B♭` dual to `B`: `𝓛_u B♭ = 0`. In
coordinates, `(𝓛_u B♭)(v) = ⟪DB(u), v⟫ + ⟪B, Du(v)⟫` (`UsualStrongQS.lie_flat`).

For a vacuum field, `dB♭ = 0`, and Cartan's formula gives `𝓛_u B♭ = d(B · u)`. Concretely,
`DB` is symmetric because `curl B = 0`, so `D(B · u)(v) = ⟪DB(v), u⟫ + ⟪B, Du(v)⟫ = (𝓛_u B♭)(v)`
(`fderiv_inner_eq_lie_flat`). Hence `B · u` is constant on every connected open set, and
eq. [sq] holds there with `C_s` constant (`UsualStrongQS.strongQS`). Proposition [strong] then
gives weak quasisymmetry off the zeros of `B` (`UsualStrongQS.weakQS`).

The condition `u(|B|) = 0` of the usual definition is not assumed: it follows, by Proposition
[strong].
-/

open scoped RealInnerProductSpace Gradient
open Set Metric

@[expose] public section
noncomputable section

namespace PlasmaLean.Fields.QSLinear

open PlasmaLean.Vacuum PlasmaLean.Fields

/-- **The usual strong quasisymmetry condition on `T`**: a nowhere-zero differentiable
generator `u` and a `C²` potential `ψ` with `B × u = ∇ψ`, `div u = 0` and `𝓛_u B♭ = 0`,
written in coordinates as `⟪DB(u), v⟫ + ⟪B, Du(v)⟫ = 0` for all `v`. -/
structure UsualStrongQS (B u : Space → Space) (ψ : Space → ℝ) (T : Set Space) : Prop where
  /-- The generator is differentiable on `T`. -/
  u_diff : ∀ x ∈ T, DifferentiableAt ℝ u x
  /-- The generator does not vanish on `T`. -/
  u_ne : ∀ x ∈ T, u x ≠ 0
  /-- The potential is `C²` on `T`. -/
  psi_contDiff : ∀ x ∈ T, ContDiffAt ℝ 2 ψ x
  /-- `B × u = ∇ψ`. -/
  cross_eq : ∀ x ∈ T, cross (B x) (u x) = gradient ψ x
  /-- `div u = 0`. -/
  div_eq : ∀ x ∈ T, fieldDiv u x = 0
  /-- `𝓛_u B♭ = 0`. -/
  lie_flat : ∀ x ∈ T, ∀ v : Space, ⟪fderiv ℝ B x (u x), v⟫ + ⟪B x, fderiv ℝ u x v⟫ = 0

/-- **Cartan's formula for a vacuum field**: `D(B · u)(v) = (𝓛_u B♭)(v)`, since `dB♭ = 0`. -/
theorem fderiv_inner_eq_lie_flat {D : Set Space} {B u : Space → Space} (hB : VacuumField D B)
    {x : Space} (hx : x ∈ D) (hu : DifferentiableAt ℝ u x) (v : Space) :
    fderiv ℝ (fun y => ⟪B y, u y⟫) x v = ⟪fderiv ℝ B x (u x), v⟫ + ⟪B x, fderiv ℝ u x v⟫ := by
  have hBx : DifferentiableAt ℝ B x :=
    (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds hx)).differentiableAt (by norm_num)
  rw [(hBx.hasFDerivAt.inner ℝ hu.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply]
  have hsymm := PlasmaLean.Forms.inner_apply_symm_of_curlOp_eq_zero (hB.curl_eq_zero x hx) v
    (u x)
  rw [hsymm]
  ring

/-- **The usual strong condition gives eq. [sq] with `C_s` constant** on a connected open
`T ⊆ D`: `B · u` is constant there. -/
theorem UsualStrongQS.strongQS {D T : Set Space} {B u : Space → Space} {ψ : Space → ℝ}
    (h : UsualStrongQS B u ψ T) (hB : VacuumField D B) (hTD : T ⊆ D) (hT : IsOpen T)
    (hTc : IsPreconnected T) {x₀ : Space} (hx₀ : x₀ ∈ T) :
    StrongQS B u ψ (fun _ => ⟪B x₀, u x₀⟫) T := by
  have hBd : ∀ x ∈ T, DifferentiableAt ℝ B x := fun x hx =>
    (hB.contDiffOn.contDiffAt (hB.isOpen.mem_nhds (hTD hx))).differentiableAt (by norm_num)
  have hdiff : DifferentiableOn ℝ (fun y => ⟪B y, u y⟫) T := fun x hx =>
    ((hBd x hx).inner ℝ (h.u_diff x hx)).differentiableWithinAt
  have hzero : T.EqOn (fderiv ℝ (fun y => ⟪B y, u y⟫)) 0 := fun x hx => by
    ext v
    rw [fderiv_inner_eq_lie_flat hB (hTD hx) (h.u_diff x hx), h.lie_flat x hx v]
    rfl
  exact ⟨h.u_diff, h.u_ne, h.psi_contDiff, differentiable_const _, h.cross_eq,
    fun x hx => hT.is_const_of_fderiv_eq_zero hTc hdiff hzero hx hx₀, h.div_eq⟩

/-- **The usual strong condition holds on a ball as eq. [sq] with `C_s` constant.** -/
theorem UsualStrongQS.exists_ball_strongQS {D T : Set Space} {B u : Space → Space}
    {ψ : Space → ℝ} (h : UsualStrongQS B u ψ T) (hB : VacuumField D B) (hTD : T ⊆ D)
    (hT : IsOpen T) {x₀ : Space} (hx₀ : x₀ ∈ T) :
    ∃ r > 0, ball x₀ r ⊆ T ∧ StrongQS B u ψ (fun _ => ⟪B x₀, u x₀⟫) (ball x₀ r) := by
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hT x₀ hx₀
  have h' : UsualStrongQS B u ψ (ball x₀ r) :=
    ⟨fun x hx => h.u_diff x (hrT hx), fun x hx => h.u_ne x (hrT hx),
      fun x hx => h.psi_contDiff x (hrT hx), fun x hx => h.cross_eq x (hrT hx),
      fun x hx => h.div_eq x (hrT hx), fun x hx => h.lie_flat x (hrT hx)⟩
  exact ⟨r, hr, hrT, h'.strongQS hB (hrT.trans hTD) isOpen_ball (convex_ball x₀ r).isPreconnected
    (mem_ball_self hr)⟩

/-- **The usual strong condition implies weak quasisymmetry** off the zeros of `B`, with
generator `ξ = −u` (paper, Corollary [noqa]: "the strong condition implies the weak one
locally"). -/
theorem UsualStrongQS.weakQS {D T : Set Space} {B u : Space → Space} {ψ : Space → ℝ}
    (h : UsualStrongQS B u ψ T) (hB : VacuumField D B) (hTD : T ⊆ D) (hT : IsOpen T)
    (hne : ∀ x ∈ T, B x ≠ 0) : WeakQS B (-u) ψ T := by
  have hloc : ∀ x ∈ T, ∃ r > 0, ball x r ⊆ T ∧ WeakQS B (-u) ψ (ball x r) := fun x hx => by
    obtain ⟨r, hr, hrT, hs⟩ := h.exists_ball_strongQS hB hTD hT hx
    exact ⟨r, hr, hrT, hs.weakQS hB (hrT.trans hTD) isOpen_ball fun y hy => hne y (hrT hy)⟩
  choose r hr hrT hw using hloc
  exact ⟨fun x hx => (hw x hx).normB_diff x (mem_ball_self (hr x hx)),
    fun x hx => (hw x hx).xi_diff x (mem_ball_self (hr x hx)),
    fun x hx => (hw x hx).psi_diff x (mem_ball_self (hr x hx)),
    fun x hx => (hw x hx).xi_ne x (mem_ball_self (hr x hx)),
    fun x hx => (hw x hx).div_free x (mem_ball_self (hr x hx)),
    fun x hx => (hw x hx).cross_eq x (mem_ball_self (hr x hx)),
    fun x hx => (hw x hx).qs x (mem_ball_self (hr x hx))⟩

end PlasmaLean.Fields.QSLinear
