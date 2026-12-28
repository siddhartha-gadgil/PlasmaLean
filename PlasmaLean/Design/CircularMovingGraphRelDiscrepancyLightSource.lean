/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyReadout
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedJoint

/-! # The signed electric and magnetic sources on a fixed ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

namespace Maxwell

variable {t R L : ℝ} {a : Space} {D : Set Space}
    {X Y J G : Spacetime → Space} {ρ : Spacetime → ℝ}
    {A B U V : Space → Space} {φ : ℝ × Space → ℝ} {k : Space → ℝ}

variable {m q : Fin 6 → ℝ} {F : Fin 6 → XP → ℝ}
    {p : Retarded.Profile} {b : Symbol}

theorem read_light (c : IsCompact D) (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i)
    (q : Fin 6 → ℝ) (h : ContDiff ℝ ∞ k) (cc : ∀ i, Continuous (p i)) (d : Smooth b)
    (w : Ray) (u : Spacetime → ℝ) (v : Spacetime → Covector)
    (l : ∀ x i z, u x * q i + v x (chargeFlow m q i z) = test (light k t w p b) i (x,z)) :
    (∫ x, readout u v (densityOf q L F) (currentOf m q L F) x ∂tube t D) =
      ∑ i, ∫ y, F i y * test (light k t w p b) i y ∂sectionMeasure t D (closedBall 0 L) := by
  have j (i) := (Rays.ray_int (f i) (light_cont cc d (h.of_le (by simp)) t i)
    (phase_box t L c)).2 w
  erw [reaction_fubini j]
  apply integral_congr_ae
  filter_upwards [readout_eq f pm q u v] with x hx
  simp_rw [hx,l]

def factor (t : ℝ) (w e : Space) (k : Space → ℝ) (x : Spacetime) :=
  (t-x.fst) * fderiv ℝ k (foot t w (x.fst,x.snd)) e

def dot (e : Space) : Covector := innerSL ℝ e

theorem dot_apply (e x : Space) : dot e x = ⟪x,e⟫ := by rw [dot,innerSL_apply_apply,real_inner_comm]

theorem electric_moment (c : IsCompact D) (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i)
    (q : Fin 6 → ℝ) (h : ContDiff ℝ ∞ k) (w : Ray) (e : Space) :
    (∫ x, source (currentOf m q L F) 0 (densityOf q L F) e k t w x ∂tube t D) =
      ∑ i, ∫ y, F i y * test (light k t w (Retarded.charge m q e) (Retarded.electric m q e)) i y
        ∂sectionMeasure t D (closedBall 0 L) := by
  let v := fun x : Spacetime => (-k (foot t w (x.fst,x.snd)) + factor t w w k x) • dot e
  refine Eq.trans ?_ (read_light c f pm q h (charge_cont pm q e) (electric_smooth pm q e) w
    (factor t w e k) v ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have z : cross e 0 = 0 := map_zero (crossBilinear e)
    simp [source,readout,v,factor,dot_apply,z]
    ring
  intro x i z
  simp [test,Retarded.light,Retarded.charge,Retarded.electric,chargeFlow,factor,v,dot_apply,foot]
  ring

theorem magnetic_moment (c : IsCompact D) (f : FinitePhase t L D F) (pm : ∀ i, 0 < m i)
    (q : Fin 6 → ℝ) (h : ContDiff ℝ ∞ k) (w : Ray) (e : Space) :
    (∫ x, source 0 (-currentOf m q L F) 0 e k t w x ∂tube t D) =
      ∑ i, ∫ y, F i y * test (light k t w 0 (Retarded.magnetic m q e)) i y
        ∂sectionMeasure t D (closedBall 0 L) := by
  let v := fun x : Spacetime => (t-x.fst) •
    ((fderiv ℝ k (foot t w (x.fst,x.snd))).comp (crossBilinear e))
  refine Eq.trans ?_ (read_light c f pm q h (p:=0) (fun _ => continuous_const)
    (magnetic_smooth pm q e) w 0 v ?_)
  · apply integral_congr_ae
    filter_upwards with x
    have z (d : Space) : cross e (-d) = -cross e d := map_neg (crossBilinear e) d
    simp [source,readout,v,z,crossBilinear_apply]
  intro x i z
  simp [test,Retarded.light,Retarded.magnetic,chargeFlow,v,foot,crossBilinear_apply]
  ring

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
