/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedWallPhysicalFastColdBudget

/-! # Conditional SI tests at finite geometry and pressure-compensated upper bounds -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched
open PhaseData CoilControl CoilControl.SmoothBoundary CurvedFace Dilute.FirstFlux
open Fields.QSRank Vacuum RelBackground
open scoped Classical

namespace Resolved
open Kernel Flight Flight.Species Rel.Mild MaxwellGroup
open Pulse Pulse.Exterior Column Mollifier
open scoped Pointwise

namespace WallPhysical
namespace Width
variable {τ β c w Λ L M e : ℝ} {v : Device τ β}
    {x : Zone v.a c 1} {y : Zone v.a c 0.9}
    {u : Traces v} {J : Gaps u} {W : Set Space}
    {r R Rₘ C K P q l η : ℝ} {j : Space} {S : Ray.MatrixField}
    {D : ℝ → Ray.MatrixField}
    {a : Preparation} {N : ℝ} {z : Zone a c N}

open InnerProductSpace Mollifier.Residual

open Contract Burn Cuts Mild.Pulse.Spatial
variable {G Z δ : ℝ} {b : Family J x (chargeUnit Gyro.epsVac) M 10}

theorem si_enough (d : ElectronRadius x R) (p : 0 ≤ G)
    (l : 2*R*G*(4*0.000747/127) ≤ SI.light*w) :
    2*R*G/chargeUnit Gyro.epsVac ≤ w := by
  have a := charge_pos (ε:=Gyro.epsVac) (by norm_num [Gyro.epsVac])
  have r : 0 < R := (by norm_num : (0:ℝ) < 100).trans_le d.1
  have c := charge_scale.2
  rw [div_lt_iff₀ (by positivity)] at c
  have t : SI.light / chargeUnit Gyro.epsVac ≤ 4*0.000747/127 :=
    (div_le_iff₀ a).mpr (by linarith only [c])
  apply le_of_mul_le_mul_left _ light_pos
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left t (show 0 ≤ 2*R*G from by positivity)).trans l)
  ring

theorem Fixed.absolute_price (f : Fixed b W D δ)
    (d : ElectronRadius x R) (l : 2*R*9.54*(4*0.000747/127) ≤ Z) :
    ∃ ε ∈ Ioc (0:ℝ) δ,
      (∀ r ∈ Ioc (0:ℝ) ε, SI.light * threshold J x (chargeUnit Gyro.epsVac) r (D r) ≤ Z) ∧
      (∀ w Λ : ℝ, Z ≤ SI.light*w → 0 < Λ → w/Λ ≤ ε → Nonempty (Loaded b W D w Λ)) := by
  obtain ⟨i,o,h⟩ := universal_current J
  have q := charge_pos (ε:=Gyro.epsVac) (by norm_num [Gyro.epsVac])
  have p : 0 < Z := by
    have k : 0 < R := (by norm_num : (0:ℝ) < 100).trans_le d.1
    exact lt_of_lt_of_le (by positivity) l
  have n : 0 < 1 + |M| := by positivity
  have t := light_pos
  let ε := min δ (min i ((1/128)/(1+|M|)))
  have s : ε ∈ Ioc (0:ℝ) δ := ⟨lt_min f.radius.1 (lt_min o (by positivity)),min_le_left _ _⟩
  have a {r : ℝ} (e : r ∈ Ioc (0:ℝ) ε) :
      r ≤ δ ∧ M*r ≤ 1/128 ∧ CurrentPrice J cold r 9.54 := by
    obtain ⟨x,y,z⟩ := (show r ≤ δ ∧ r ≤ i ∧ r ≤ (1/128)/(1+|M|) from by
      simpa only [ε,le_min_iff] using e.2)
    exact ⟨x,(mul_le_mul_of_nonneg_right (show M ≤ 1+|M| from by linarith [le_abs_self M])
      e.1.le).trans ((le_div_iff₀' n).mp z),h r ⟨e.1,y⟩⟩
  refine ⟨ε,s,?_,?_⟩
  · intro r e
    obtain ⟨x,y,z⟩ := a e
    rw [← le_div_iff₀' t]
    refine (f.at_ratio d q ⟨e.1,x⟩ y z (by norm_num)).trans (si_enough d (by norm_num) ?_)
    rwa [mul_div_cancel₀ _ t.ne']
  intro w Λ y pl e
  have pw := pos_of_mul_pos_right (p.trans_le y) t.le
  obtain ⟨x,i,z⟩ := a (r:=w/Λ) ⟨div_pos pw pl,e⟩
  exact f.at_price d q pw pl x i z (si_enough d (by norm_num) (l.trans y))

theorem Fixed.absolute (f : Fixed b W D δ) :
    ∃ ε ∈ Ioc (0:ℝ) δ,
      (∀ r ∈ Ioc (0:ℝ) ε,
        SI.light * threshold J x (chargeUnit Gyro.epsVac) r (D r) ≤ 0.110) ∧
      (∀ w Λ : ℝ, 0.110 ≤ SI.light*w → 0 < Λ → w/Λ ≤ ε → Nonempty (Loaded b W D w Λ)) :=
  f.absolute_price (radius_electron x) (by norm_num)

theorem Fixed.absolute_sharp (f : Fixed b W D δ) (s : v.a.Sharp) :
    ∃ ε ∈ Ioc (0:ℝ) δ,
      (∀ r ∈ Ioc (0:ℝ) ε,
        SI.light * threshold J x (chargeUnit Gyro.epsVac) r (D r) ≤ 0.0853) ∧
      (∀ w Λ : ℝ, 0.0853 ≤ SI.light*w → 0 < Λ → w/Λ ≤ ε → Nonempty (Loaded b W D w Λ)) :=
  f.absolute_price (radius_sharp x s) (by norm_num)

end Width

end WallPhysical
end Resolved
end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
