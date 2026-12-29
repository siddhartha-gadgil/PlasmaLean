/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelEinsteinAnchorScale

/-! # Pressure and momentum curvature cannot both be made small by scaling -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
namespace Anchor

open Set Filter Topology Fields MeasureTheory Real Metric
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl PlasmaLean.Circular.CoilControl.Newton
open scoped RealInnerProductSpace Interval

variable {q : Plan} {t m M β x y D A B J Q f C r R : ℝ}
    {S T : MetricSheet t m M β}

theorem curvature_cap (g : GaugePair q x y D A B J Q) (tube : g.setup.Tube f)
    {v : Newton.Angles} (hv : v ∈ Newton.strip q.s) :
    ‖g.Q₀ v‖ ≤ q.M := by
  have h : g.setup.tube 0 v ((flatLift 0).state v) :=
    ⟨mem_ball_self q.disc,hv,by
      change dist _ ((flatLift 0).state v) ≤ _
      rw [dist_self]
      exact (half_pos q.hr).le⟩
  have b := (tube.bounds 0 v _ h).2.2
  have eq : g.setup.V 0 v = g.V₀ v := by
    funext w
    simp [GaugePair.setup,flatSetup,pencilField]
  rw [flat_state,Setup.twist,eq] at b
  simpa only [Setup.position,Setup.momentum,zero_div,one_pow,div_one,g.q₀ v hv] using b

theorem coefficient_bound (h : S.PreparedPair T D C r R f x y) (z : Plane) :
    1.62e25 * |t| * ‖S.twistCoef (embedPoint z)‖ * ‖S.energyCoef (embedPoint z)‖ ≤ 1 := by
  obtain ⟨q,A,B,J,Q,d,w,_,_,_,he,_,_,tube,_⟩ := h
  have ps : 0 < q.s := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have hz : embedPoint z ∈ Newton.strip q.s := by simp [embedPoint,Newton.strip,ps]
  have v : ‖S.twistCoef (embedPoint z)‖ ≤ q.M := curvature_cap d.pair tube hz
  have e : 81 * |t| * ‖S.energyCoef (embedPoint z)‖ ≤ q.e := by
    have b := (d.energy _ hz).1
    have n := (norm_nonneg _).trans b
    have m := mul_le_mul b d.drop (abs_nonneg _) n
    linarith only [he,m]
  have m := mul_le_mul v e (by positivity) q.hM
  linarith only [cap tube w,m]

def momentum (S : MetricSheet t m M β) (z : Plane) := fderiv ℝ S.F z (1,0)

theorem root_real (S : MetricSheet t m M β) {z : Plane} {s : ℝ}
    (good : S.f.Good s (embedPoint z) ((embedPoint z).1,S.P (embedPoint z))) :
    0 < S.g.disc s z (momentum S z) ∧
    S.rootAt s (embedPoint z) = (S.g.root s z (momentum S z) : ℂ) := by
  have slit : S.f.disc s (embedPoint z) (S.P (embedPoint z)) ∈ Complex.slitPlane := good.slit
  obtain ⟨a,b,c,e⟩ := S.ext z
  have id : S.f.disc s (embedPoint z) (S.P (embedPoint z)) = (S.g.disc s z (momentum S z) : ℂ) := by
    simp [ComplexMetric.disc,ComplexMetric.level,ComplexMetric.det,a,b,c,e,S.lift.first,momentum,
      MetricData.disc,MetricData.level,MetricData.det]
  rw [id] at slit
  have hd : 0 < S.g.disc s z (momentum S z) := by simpa [Complex.slitPlane] using slit
  refine ⟨hd,?_⟩
  rw [MetricSheet.rootAt,S.lift.first]
  exact S.f.restrict_root S.ext _ _ _ hd

theorem values (h : S.PreparedPair T D C r R f x y) (z : Plane)
    (pt : 0 < t) (pc : 0 < S.g.c z) (pd : 0 < S.g.det z) :
    let u := S.g.root t z (momentum S z)
    let v := S.g.root 0 z (momentum S z)
    0 < v ∧ v ≤ u ∧ u^2 ≤ S.g.c z * S.g.level t z ∧
      ‖S.energyCoef (embedPoint z)‖ = 2/(u+v) ∧
      ‖S.twistCoef (embedPoint z)‖ = S.g.det z*S.g.level t z/u^3 := by
  obtain ⟨q,A,B,J,Q,d,_⟩ := h
  have ps : 0 < q.s := by linarith [q.run.init,q.run.pos 0,q.run.room 0]
  have hz := d.left (embedPoint z) (by simp [embedPoint,Newton.strip,ps])
  obtain ⟨hd,rt⟩ := root_real S hz.after
  obtain ⟨hd',r0⟩ := root_real S (s := 0) (by simpa using hz.before)
  rw [Complex.ofReal_zero] at r0
  intro u v
  have pv : 0 < v := Real.sqrt_pos.2 hd'
  have vu : v ≤ u := Real.sqrt_le_sqrt (by
    simp only [MetricData.disc,MetricData.level]
    linarith only [mul_pos pc pt])
  have pu := pv.trans_le vu
  have ub : u^2 ≤ S.g.c z * S.g.level t z := by
    change (Real.sqrt _)^2 ≤ _
    rw [Real.sq_sqrt hd.le,MetricData.disc]
    exact sub_le_self _ (mul_nonneg pd.le (sq_nonneg _))
  have pl : 0 < S.g.level t z :=
    pos_of_mul_pos_right ((sq_pos_of_pos pu).trans_le ub) pc.le
  obtain ⟨a,b,c,e⟩ := S.ext z
  refine ⟨pv,vu,ub,?_,?_⟩
  · rw [MetricSheet.energyCoef,rt,r0,← Complex.ofReal_add,norm_div,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (add_pos pu pv)]
    norm_num
  have eq : S.twistCoef (embedPoint z) = ((S.g.det z*S.g.level t z/u^3:ℝ) : ℂ) := by
    simp [MetricSheet.twistCoef,rt,ComplexMetric.det,a,b,c,e,MetricData.det,MetricData.level,u]
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]


end Anchor
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
