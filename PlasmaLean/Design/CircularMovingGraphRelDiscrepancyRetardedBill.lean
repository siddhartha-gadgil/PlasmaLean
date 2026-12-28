/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedData

/-! # Fiberwise comparison of the retarded cost with the cone packet -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column Column.Sheet
open Column.Change.Wedge
variable {T L C t B : ℝ} {α : Fin 6 → ℝ} {m : Fin 6 → Remove.Domain → ℝ}
    {u : Coordinates} {D : Set Space} {F Q : Slots ℝ} {G : Slots Space} {f : Cone.Box}


def driftCost (G : Slots Space) (L : ℝ) (x : Spacetime) :=
  ∑ i, ∫ p in closedBall (0:Space) L, ‖G i (x,p)‖

def multiplicity (L : ℝ) := 6 * volume.real (closedBall (0:Space) L)

theorem Data.drift (a : Data t L D F Q G u m f B) :
    ∀ᵐ x ∂region t D, driftCost G L x ≤ B * (plain F L x + multiplicity L * lift u f x) := by
  have d : ∀ᵐ x ∂region t D, ∀ i, ∀ᵐ p ∂volume.restrict (closedBall (0:Space) L),
      ‖G i (x,p)‖ ≤ B * (|F i (x,p)| + lift u f x) :=
    ae_all_iff.mpr fun i => Measure.ae_ae_of_ae_prod (a.velocity i)
  filter_upwards [d,ae_all_iff.mpr (fun i => (a.force i).prod_right_ae),
    ae_all_iff.mpr (fun i => (a.phase i).prod_right_ae)] with x b g j
  have : IsFiniteMeasure (volume.restrict (closedBall (0:Space) L)) :=
    ⟨by simpa using (isCompact_closedBall (0:Space) L).measure_lt_top (μ:=volume)⟩
  have h (i) : (∫ p in closedBall (0:Space) L, ‖G i (x,p)‖) ≤ B *
      ((∫ p in closedBall (0:Space) L, |F i (x,p)|) +
        volume.real (closedBall (0:Space) L) * lift u f x) := by
    have l := integral_mono_ae (g i).norm
      (((j i).abs.add (integrable_const (lift u f x))).const_mul B) (b i)
    erw [integral_const_mul,integral_add (j i).abs (integrable_const (lift u f x)),
      setIntegral_const,smul_eq_mul] at l
    exact l
  refine (Finset.sum_le_sum (s:=Finset.univ) fun i _ => h i).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  simp [plain,multiplicity,mul_assoc]

theorem Data.bill_eq (a : Data t L D F Q G u m f B) (α : Fin 6 → ℝ)
    (cp : IsCompact D) (w : Packet.Discrepancy T L C m) (le : t ≤ T) :
    ∀ᵐ x ∂region t D, bill α F Q G t L x =
      plain F L x + (t-x.fst)*(driftCost G L x + sharp F α L x + plain Q L x) := by
  filter_upwards [ae_all_iff.mpr (fun i => (a.force i).prod_right_ae),
    ae_all_iff.mpr (fun i => (a.phase i).prod_right_ae),
    ae_all_iff.mpr (fun i => (a.source i).prod_right_ae),
    ae_all_iff.mpr (fun i => (finite_price α cp w le i (a.phase i) (a.diff i)).prod_right_ae)]
    with x g j q h
  unfold bill plain driftCost sharp
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have l := (g i).norm.add (h i)
  have e := l.add (q i).abs
  unfold cost
  erw [integral_add (j i).abs (e.const_mul (t-x.fst)),integral_const_mul,
    integral_add l (q i).abs,integral_add (g i).norm (h i)]
  rfl

def factor (L B : ℝ) := 1+2*B+B*multiplicity L

theorem factor_pos (L : ℝ) (b : 0 ≤ B) : 0 ≤ factor L B := by
  unfold factor multiplicity
  positivity

private theorem price_scalar {u v p a h r : ℝ} (hb : 0 ≤ B)
    (hr : 0 ≤ r) (hp : 0 ≤ p) (ha : 0 ≤ a) (hh : 0 ≤ h) (up : u ≤ p) (vh : v ≤ h)
    (L : ℝ) : u+r*(B*(u+multiplicity L*a)+v+B*u) ≤ factor L B * (p+r*(p+a+h)) := by
  have m : 0 ≤ multiplicity L := by unfold multiplicity; positivity
  have q : 1 ≤ factor L B := by unfold factor; linarith [mul_nonneg hb m]
  have e : 2*B ≤ factor L B := by unfold factor; linarith [mul_nonneg hb m]
  have l : B * multiplicity L ≤ factor L B := by unfold factor; linarith
  rw [mul_add (factor ..),mul_left_comm (factor ..),mul_add (factor ..),mul_add (factor ..)]
  apply add_le_add (up.trans (le_mul_of_one_le_left hp q))
  apply mul_le_mul_of_nonneg_left _ hr
  linarith only [mul_le_mul_of_nonneg_right e hp,mul_le_mul_of_nonneg_right l ha,
    vh.trans (le_mul_of_one_le_left hh q),mul_le_mul_of_nonneg_left up hb]

theorem Data.budget (a : Data t L D F Q G u m f B) (α : Fin 6 → ℝ)
    (cp : IsCompact D) (w : Packet.Discrepancy T L C m) (le : t ≤ T) (pb : 0 ≤ B) :
    Budget t L D α F Q G
      (target u (Packet.ordinary w) f (Packet.activeSingular w α) (factor L B) t) := by
  have : IsFiniteMeasure (region t D) := Comparison.section_finite t cp
  obtain ⟨mY,C',b⟩ := target_envelope u (Packet.ordinary w) f
    (Packet.activeSingular w α) (factor L B) t
  refine ⟨a.phase,a.finite α cp w le,
    Integrable.of_bound mY.aestronglyMeasurable C' (ae_of_all _ b),?_⟩
  filter_upwards [ae_restrict_mem (section_meas t cp.measurableSet),a.drift,
    a.bill_eq α cp w le,a.reaction,ae_all_iff.mpr (fun i =>
      Measure.ae_ae_of_ae_prod (a.diff i))] with x hx d eq q s
  obtain ⟨p,h⟩ := moments u w x ⟨hx.1.1,hx.1.2.le.trans le⟩ s α
  have pr := sub_nonneg.mpr hx.1.2.le
  rw [eq]
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add d (le_refl _)) q) pr)).trans ?_
  have e := price_scalar pb pr (show 0 ≤ lift u (Packet.ordinary w) x from
    (Packet.ordinary w).nonneg ..) (show 0 ≤ lift u f x from f.nonneg ..)
    (show 0 ≤ lift u (Packet.activeSingular w α) x from (Packet.activeSingular w α).nonneg ..)
    p h L
  have r : Cone.radius t x.fst = t-x.fst := by
    rw [Cone.radius,max_eq_right hx.1.1.le,max_eq_right pr]
  simpa only [target,lift,Packet.gap,Cone.packet,r] using e

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
