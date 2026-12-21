/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularSmoothReturn
public import PlasmaLean.Design.CircularChartBounds
public import PlasmaLean.Design.CircularArcBounds
public import PlasmaLean.Theory.Circular.SlowDrift

/-! # Finite-turn confinement of magnetic field lines

A fourth-order energy defect controls section returns on the inverse
square launch scale. Two-sided estimates on the intervening arcs promote
the same confinement scale to every angle.
-/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Real Rotation Set Harmonic Axis Filter
open scoped Topology

/-- For any fixed inverse-square time window, sufficiently small launches
stay in a comparable annulus throughout each turn. The relative chart
energy drift at the sections can be made arbitrarily small. -/
theorem MagneticTwist.finite_turns {p : Poly} {g : Flow p (2*π)} {A B τ : ℝ}
    (h : g.MagneticTwist A B τ) (hh : IsHarmonic p) (hp : Seed.Fits p)
    (hA : 0 < A) (hB : 0 < B)
    (ha : (5/2+3)*B/omega=A) (hb : (3-5/2)*A/omega=B) :
    ∃ (Q H : Plane → Plane) (l L : ℝ), QuadraticMap Q ∧ CubicMap H ∧ 0 < l ∧ 0 < L ∧
      ∀ K ε : ℝ, 0 < K → 0 < ε → ∀ᶠ z in 𝓝 (0:Plane),
      ∀ n : ℕ, (n:ℝ)*‖z‖^2 ≤ K →
        let w := g.returnMap^[n] z
        |chartEnergy Q H A B w - chartEnergy Q H A B z| ≤ ε*‖z‖^2 ∧
        g.u w 0 = w ∧ ∀ t ∈ Icc 0 (2*π),
          HasDerivAt (g.u w) (speed p t (g.u w t)) t ∧
          0 < 1+(g.u w t).1 ∧ 1/2 < density p t (g.u w t).1 (g.u w t).2 ∧
          l*‖z‖ ≤ ‖g.u w t‖ ∧ ‖g.u w t‖ ≤ L*‖z‖ := by
  obtain ⟨Q,H,_,norm,cu,_,_,uniform,_⟩ := h
  obtain ⟨c,C,hc,hC,quad⟩ := chart_bounds hA hB norm.1 cu
  have drift := tiny_drift uniform hA hB ha hb
  have r0 : g.returnMap 0 = 0 := g.zero _ ⟨neg_le_self (by positivity),le_rfl⟩
  have i0 : chartEnergy Q H A B 0 = 0 := by
    simp [chartEnergy,chart_zero norm.1 cu,energy,ellipseDot]
  obtain ⟨l,L,hl,hL,iter⟩ := slow_drift_bounds r0 (g.return_smooth hh hp 1).continuousAt
    i0 hc hC quad drift
  obtain ⟨M,hM,arc⟩ := g.arc_bounds hh hp
  refine ⟨Q,H,l/M,M*L,norm.1,cu,by positivity,by positivity,?_⟩
  obtain ⟨δ,hδ,good⟩ := Metric.eventually_nhds_iff.mp (g.solution.and arc)
  have small : ∀ᶠ z in 𝓝 (0:Plane), L*‖z‖ < δ :=
    (show ContinuousAt (fun z : Plane => L*‖z‖) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hδ))
  intro K ε hk he
  filter_upwards [iter K ε hk he,small] with z hz hs n hn
  obtain ⟨lo,hi,de⟩ := hz n hn
  obtain ⟨sol,bound⟩ := good (y := g.returnMap^[n] z)
    (by rw [dist_zero_right]; exact hi.trans_lt hs)
  refine ⟨de,sol.1,?_⟩
  intro t ht
  have ht' : t ∈ Icc (-(2*π)) (2*π) :=
    ⟨(neg_nonpos.mpr (by positivity)).trans ht.1,ht.2⟩
  obtain ⟨hd,hx,hdens⟩ := sol.2 t ht'
  obtain ⟨upper,lower⟩ := bound t ht
  refine ⟨hd,hx,hdens,?_,?_⟩
  · rw [div_mul_eq_mul_div,div_le_iff₀ hM,mul_comm _ M]
    exact lo.trans lower
  · rw [mul_assoc]
    exact upper.trans (mul_le_mul_of_nonneg_left hi hM.le)

end PlasmaLean.Circular.Construction.Flow
