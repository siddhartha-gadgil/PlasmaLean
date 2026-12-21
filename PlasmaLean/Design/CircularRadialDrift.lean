/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularUniformTurn
public import PlasmaLean.Design.CircularEllipseRadius
public import PlasmaLean.Design.CircularJacobian

/-! # Consequences of a nonzero radial coefficient -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

variable {p : Poly} {g : Flow p (2*π)} {Q H : Plane → Plane} {A B τ ρ : ℝ}

def chartEnergy (Q H : Plane → Plane) (A B : ℝ) (z : Plane) :=
  energy A B (chart Q H z)

theorem chartEnergy_cont (hq : QuadraticMap Q) (ch : CubicMap H) (A B : ℝ) :
    Continuous (chartEnergy Q H A B) := by
  have cq := quadratic_cont hq
  have c := ch.cont
  unfold chartEnergy chart energy ellipseDot
  fun_prop

theorem chartEnergy_pos (hA : 0 < A) (hB : 0 < B)
    (h0 : chart Q H 0 = 0) {s : Set Plane} (hs : s ∈ 𝓝 (0:Plane)) (inj : InjOn (chart Q H) s) :
    ∀ᶠ z in 𝓝[≠] (0:Plane), 0 < chartEnergy Q H A B z := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds hs,self_mem_nhdsWithin] with z hz hn
  have ne : chart Q H z ≠ 0 := fun e => hn (inj hz (mem_of_mem_nhds hs) (e.trans h0.symm))
  have alt : (chart Q H z).1 ≠ 0 ∨ (chart Q H z).2 ≠ 0 := by
    by_contra! h
    exact ne (Prod.ext h.1 h.2)
  unfold chartEnergy energy ellipseDot
  rw [mul_assoc,mul_assoc (A/B),← sq,← sq]
  rcases alt with h|h <;> positivity

/-- If the radial coefficient has a sign, the same strict inequality
holds throughout a punctured neighbourhood in the original plane. -/
theorem UniformTurn.drift (h : g.UniformTurn Q H A B τ ρ)
    (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) (hn : ρ ≠ 0) :
    ∀ᶠ z in 𝓝[≠] (0:Plane),
      0 < ρ * (chartEnergy Q H A B (g.returnMap z) - chartEnergy Q H A B z) := by
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (h |ρ| (abs_pos.mpr hn)))
  filter_upwards [ellipse_radius hA hB δ hd] with z hz
  obtain ⟨e,α,he,ed,rfl⟩ := hz
  have b := (hδ (y := e) (by simpa [Real.dist_eq,abs_of_pos he] using ed)
    (show e ≠ 0 from he.ne') α).2.2
  let z := ellipse A B α
  have eq : g.radialShift Q H A B z e =
      chartEnergy Q H A B (g.returnMap (e • z)) - chartEnergy Q H A B (e • z) := by
    unfold radialShift chartEnergy energy prediction
    rw [ellipse_invariant A B ha hb]
    rfl
  rw [eq] at b
  have ep : 0 < e^4 := by positivity
  rcases lt_or_gt_of_ne hn with neg|pos
  · rw [abs_of_neg neg] at b
    apply mul_pos_of_neg_of_neg neg
    have t := (div_lt_iff₀ ep).mp (sub_lt_iff_lt_add.mp (abs_lt.mp b).2)
    simpa only [neg_add_cancel,zero_mul] using t
  · rw [abs_of_pos pos] at b
    exact mul_pos pos ((div_pos_iff_of_pos_right ep).mp (by linarith [(abs_lt.mp b).1]))

end PlasmaLean.Circular.Construction.Flow
