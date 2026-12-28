/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyRetardedComponents

/-! # From local signed transport identities to the spherical comparison -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open MaxwellGroup Flight Flight.Species RelJump MaxwellGroup.Kirchhoff Retarded
open Average (Spacetime)
open scoped ENNReal ContDiff RealInnerProductSpace

open Column Column.Sheet
variable {m q α : Fin 6 → ℝ} {c : Coordinates} {T L t H : ℝ}
    {f d g : Cone.Box} {rate : Fin 6 → ℝ → ℝ}

def target (c : Coordinates) (d f g : Cone.Box) (H t : ℝ) (y : Spacetime) :=
  H * lift c (Cone.packet d f g t) y

theorem target_envelope (c : Coordinates) (d f g : Cone.Box) (H t : ℝ) :
    Envelope (target c d f g H t) := by
  obtain ⟨j,B,u⟩ := lift_envelope c (Cone.packet d f g t)
  exact ⟨measurable_const.mul j,‖H‖*B,fun x => by
    rw [target,norm_mul]
    exact mul_le_mul_of_nonneg_left (u _) (norm_nonneg _)⟩

/-- Local Kinetic and Maxwell identities on arbitrary observation balls.
All data may be chosen locally except for the common phase and field bounds. -/
def Witness (t L : ℝ) (m q : Fin 6 → ℝ) (rate : Fin 6 → ℝ → ℝ) (α : Fin 6 → ℝ)
    (c : Coordinates) (d f g : Cone.Box) (H : ℝ) : Prop :=
  ∀ n : ℕ, ∃ (D : Set Space) (F Q : Slots ℝ) (G : Slots Space) (E B : Space → Space),
    IsCompact D ∧ closedBall 0 (n+t) ⊆ D ∧
    Budget t L D α F Q G (target c d f g H t) ∧
    Both t L 0 n D m q rate F Q G E B ∧
    ∀ᵐ x ∂volume.restrict (ball (0:Space) n),
      lift c f (WithLp.toLp 2 (t,x)) ≤ ‖E x‖ + ‖B x‖

theorem space_to_frame (c : Coordinates) (f : Cone.Box) (v : Cone.Tangent) (t z : ℝ) :
    lift c f (WithLp.toLp 2 (t,c.point v z)) = f.val t z v := by
  change Change.Wedge.Packet.gap f (t,c.O ((c.O.symm (stack v z)+c.origin)-c.origin)) = _
  rw [add_sub_cancel_right,LinearIsometryEquiv.apply_symm_apply,Change.Wedge.Packet.gap_stack]

theorem m25 (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) (sg : Sample.Singular L rate)
    (off : ∀ i, α i ≤ 0 → ∀ r > 0, rate i r = 0) (ph : 0 ≤ H)
    (w : ∀ᵐ t ∂volume.restrict (Icc 0 T), Witness t L m q rate α c d f g H) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ z : ℝ, ∀ᵐ x,
      f.val t z x ≤ N * Cone.retarded (Cone.packet d f g t) t z x := by
  obtain ⟨A,pa,r⟩ := both_estimate pm q sg off
  refine ⟨A*H*(2*π),by positivity,?_⟩
  filter_upwards [w] with t wt
  have bd (n : ℕ) : ∀ᵐ x : Space, x ∈ ball (0:Space) n →
      lift c f (WithLp.toLp 2 (t,x)) ≤ A * wave t (target c d f g H t) x := by
    apply (ae_restrict_iff' measurableSet_ball).mp
    obtain ⟨D,F,Q,G,E,B,cp,sub,bg,k,j⟩ := wt n
    filter_upwards [r cp sub (target_envelope c d f g H t) (fun y =>
      mul_nonneg ph ((Cone.packet d f g t).nonneg ..)) bg k,j] with x hx h
    exact h.trans hx
  have b : ∀ᵐ x : Space, lift c f (WithLp.toLp 2 (t,x)) ≤
      A * wave t (target c d f g H t) x := by
    filter_upwards [ae_all_iff.mpr bd] with x hx
    obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
    exact hx n (mem_ball_zero_iff.mpr hn)
  have v := ((c.frame_preserving.symm c.frame).comp
    (Measure.measurePreserving_swap (μ:=volume) (ν:=volume))).quasiMeasurePreserving.ae b
  filter_upwards [Measure.ae_ae_of_ae_prod v] with z hz
  filter_upwards [hz] with x hx
  change lift c f (WithLp.toLp 2 (t,c.point x z)) ≤
      A * wave t (target c d f g H t) (c.point x z) at hx
  rw [space_to_frame,show wave t (target c d f g H t) (c.point x z) =
      H * wave t (lift c (Cone.packet d f g t)) (c.point x z) from integral_const_mul _ _,
    lift_wave] at hx
  exact hx.trans_eq (by ring)

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
