/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularContactBounds

/-! # Lipschitz control of the pressure differential from anchors -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Set Harmonic Axis Filter MeasureTheory Control
open scoped Topology

open Fields Forms Contract
open scoped RealInnerProductSpace


variable {A : ℝ × ℝ → ℝ × ℝ →L[ℝ] Space} {F G : ℝ × ℝ → ℝ}
variable {c C D r ε : ℝ} {q : ℝ × ℝ}

variable {R : ℝ} {L : NNReal} {P : ℝ × ℝ →L[ℝ] ℝ}


variable {p : Poly} {U z : ℝ → ℝ → ℝ} {ι : ℝ}


theorem IrrationalTorus.pressure_differential (h : IrrationalTorus p U z ι) (hh : IsHarmonic p)
    {t : ℝ} (ht : 0 ≤ t) :
    let K := torusMap U z
    let B := target p ∘ K
    let A := pressureMetric K B t
    ∃ D M : ℝ, 0 < D ∧ 0 < M ∧ ∀ {m F}, PeriodLift A m F →
      (∀ q, CriticalAnchor A m q → QuadraticContact F q D ∧
        ∀ y, CriticalAnchor A m y → ‖fderiv ℝ F y-fderiv ℝ F q‖ ≤ M*‖y-q‖) ∧
      (ViscosityEikonal A F →
        (∀ q, CriticalAnchor A m q → ∀ y P, Reachable F y P →
          ‖P-fderiv ℝ F q‖ ≤ M*‖y-q‖) ∧
        (ViscosityEikonal A (-F) ↔ Differentiable ℝ F ∧
          ∀ q y, ‖fderiv ℝ F y-fderiv ℝ F q‖ ≤ M*‖y-q‖)) := by
  intro K B A
  have emb := h.2.2.2.2.1
  have b := h.seed_form hh
  obtain ⟨a,_,pa,_,bounds⟩ := h.seed_norm_bounds hh
  have pos (q) : 0 < ‖B q‖ := pa.trans_le (bounds q).1
  obtain ⟨c,C,cp,Cp,metric⟩ := pressure_metric_bounds_on t ht emb b (fun q => norm_pos_iff.mp (pos q))
  obtain ⟨bd,lip⟩ := metric t ⟨ht,le_rfl⟩
  obtain ⟨ca,px,pt,_⟩ := pressureMetric_regular emb b ht
  obtain ⟨D,pd,sc⟩ := h.pressure_quadratic hh ht
  have lo := fun q v => (bd q v).1
  have hi := fun q v => (bd q v).2
  refine ⟨D,max (3*D) (4*(C.toNNReal:ℝ)),pd,lt_max_of_lt_left (by positivity),?_⟩
  intro m G g
  have lf := g.1.lipschitz (fun x => ContinuousLinearMap.opNorm_le_bound _ Cp.le (hi x))
  have atQ (q) (hq : CriticalAnchor A m q) :=
    hq.quadratic ca px pt cp Cp lo hi lip pd sc g
  have reach (y) (d : DifferentiableAt ℝ G y) : Reachable G y (fderiv ℝ G y) :=
    ⟨fun _ => y,fun _ => d,tendsto_const_nhds,tendsto_const_nhds⟩
  constructor
  · intro q hq
    refine ⟨atQ q hq,?_⟩
    intro y hy
    exact (atQ q hq).global_bound pd lf
      (reach y (hy.differentiable ca px pt cp Cp lo hi lip g))
      (fun v hv => (le_abs_self _).trans (atQ y hy v hv))
  intro sol
  have up := sc g sol
  refine ⟨fun q hq y P r => (atQ q hq).global_bound pd lf r (up.support pd lf r),?_,?_⟩
  · intro rev
    have df := ((sol.reverse_iff g.1 cp Cp lo hi lip).mp rev).differentiable one_ne_zero
    refine ⟨df,?_⟩
    intro q y
    have r := reach y (df y)
    exact (up.two_sided (sc g.opposite rev) pd lf df q).global_bound pd lf r (up.support pd lf r)
  · exact fun d => sol.reverse_of_diff g.1 ca d.1


theorem IrrationalTorus.corner_distance (h : IrrationalTorus p U z ι) (hh : IsHarmonic p)
    {t : ℝ} (ht : 0 ≤ t) :
    let K := torusMap U z
    let A := pressureMetric K (target p ∘ K) t
    ∃ M : ℝ, 0 < M ∧ ∀ {m F}, PeriodLift A m F → ViscosityEikonal A F →
      ∀ y P Q, Reachable F y P → Reachable F y Q →
      ∀ q, CriticalAnchor A m q → ‖P-Q‖/(2*M) ≤ dist q y := by
  intro K A
  obtain ⟨_,M,_,pm,b⟩ := h.pressure_differential hh ht
  refine ⟨M,pm,?_⟩
  intro m G g sol y P Q p r q a
  have cmp := ((b g).2 sol).1 q a y
  rw [dist_comm,dist_eq_norm,div_le_iff₀ (by positivity)]
  have tr := norm_sub_le_norm_sub_add_norm_sub P (fderiv ℝ G q) Q
  linarith [cmp P p,cmp Q r,norm_sub_rev Q (fderiv ℝ G q)]

end PlasmaLean.Circular.Construction.Flow
