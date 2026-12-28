/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedAzimuth
public import PlasmaLean.Design.CircularMovingGraphRelColumnWedgePacketCartesian
public import PlasmaLean.Design.CircularMovingGraphRelColumnSheetMeasure

/-! # Exact transfer from the physical solid angle to the transverse kernel -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column Column.Sheet Column.Change.Wedge.Packet

def lift (c : Coordinates) (f : Cone.Box) (x : Spacetime) :=
  Change.Wedge.Packet.gap f (x.fst,c.O (x.snd-c.origin))

theorem lift_envelope (c : Coordinates) (f : Cone.Box) :
    Envelope (lift c f) := by
  refine ⟨(Change.Wedge.Packet.gap_meas f).comp (show Measurable (fun x : Spacetime =>
    (x.fst,c.O (x.snd-c.origin))) by fun_prop), f.bound, fun x => ?_⟩
  unfold lift Change.Wedge.Packet.gap
  rw [Real.norm_of_nonneg (f.nonneg ..)]
  exact f.le ..

theorem stack_move (v : Cone.Tangent) (z r u a : ℝ) :
    stack v z + r • unitPoint u a = stack (v+r • Cone.transverse u a) (z+r*u) := by
  ext i
  fin_cases i <;> rfl

theorem lift_point (c : Coordinates) (f : Cone.Box) (v : Cone.Tangent)
    (t z : ℝ) (w : Ray) (s : ℝ) :
    lift c f (along t (c.point v z) (w,s)) =
      Change.Wedge.Packet.gap f (s,stack v z + (t-s) • c.O (w:Space)) := by
  change Change.Wedge.Packet.gap f (s,c.O ((c.O.symm (stack v z)+c.origin+(t-s) • (w:Space))-c.origin)) = _
  rw [add_right_comm,add_sub_cancel_right,map_add,map_smul,LinearIsometryEquiv.apply_symm_apply]

theorem sky_slice (c : Coordinates) (f : Cone.Box) (v : Cone.Tangent)
    (t z s : ℝ) :
    (∫ w : Ray, lift c f (along t (c.point v z) (w,s)) ∂sphereLaw) =
      2*π * ∫ u in Ioc (-1:ℝ) 1, ∫ a in Ioc (0:ℝ) 1,
        f.val s (z+(t-s)*u) (v+(t-s) • Cone.transverse u a) := by
  let g (x : Space) := Change.Wedge.Packet.gap f (s,stack v z+(t-s) • x)
  have j : Measurable g := (Change.Wedge.Packet.gap_meas f).comp (show Measurable
    (fun x : Space => (s,stack v z+(t-s) • x)) by fun_prop)
  have b (x) : ‖g x‖ ≤ f.bound := by
    unfold g Change.Wedge.Packet.gap
    rw [Real.norm_of_nonneg (f.nonneg ..)]
    exact f.le ..
  simp_rw [lift_point]
  refine ((preserves_solidAngle c.O).integral_comp
    (onDirections c.O).measurableEmbedding (fun w => g w)).trans ?_
  rw [sky _ j b]
  simp only [g,stack_move,gap_stack]

theorem lift_wave (c : Coordinates) (f : Cone.Box) (v : Cone.Tangent) (t z : ℝ) :
    wave t (lift c f) (c.point v z) = 2*π * Cone.retarded f t z v := by
  have m : Measurable (fun p : Cone.Ray => ((Cone.slice t z p).1,(Cone.slice t z p).2,
      v+Cone.shift t p)) := by
    have k : Measurable (Cone.slice t z) := by unfold Cone.slice; fun_prop
    exact k.fst.prodMk (k.snd.prodMk (measurable_const.add (Cone.shift_meas t)))
  have i : Integrable (fun p : Cone.Ray => f.val (Cone.slice t z p).1 (Cone.slice t z p).2
      (v+Cone.shift t p)) (Cone.rayMeasure t) :=
    Integrable.of_bound (f.meas.comp m).aestronglyMeasurable f.bound (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (f.nonneg ..)]
      exact f.le ..)
  rw [wave,integral_prod_symm _ ((lift_envelope c f).ray _ _),Cone.retarded,
    integral_prod _ i,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [i.prod_right_ae] with s hs
  rw [integral_prod _ hs]
  exact sky_slice c f v t z s

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
