/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellInt

/-! # The coupled weak identity for a single ray -/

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

theorem Evolution.neg (d : Evolution t D X Y J A U) :
    Evolution t D (-X) (-Y) (-J) (-A) (-U) := by
  intro φ p e
  have q (x : Spacetime) : response (-X) (-Y) (-J) e φ x = -response X Y J e φ x := by
    have j (v : Space) : cross e (-v) = -cross e v := map_neg (crossBilinear e) v
    simp only [response,Pi.neg_apply,inner_neg_left,j,show ∀ b : ℝ, ∀ v : Space,
      (-b,-v) = -(b,v) from fun _ _ => rfl,map_neg]
    ring
  simp_rw [q,integral_neg,← d φ p e]
  simp [face,integral_neg]
  ring

theorem ray_finite
    (c : IsCompact D) (ix : Integrable X (tube t D)) (iy : Integrable Y (tube t D))
    (ij : Integrable J (tube t D)) (ig : Integrable G (tube t D)) (ir : Integrable ρ (tube t D))
    (h : ContDiff ℝ ∞ k) (w : Ray) (e : Space) :
    Integrable (fun x => waveError k x.snd (t-x.fst) w * ⟪X x,e⟫ + source J G ρ e k t w x)
      (tube t D) := by
  simp_rw [← reduction (Y:=Y) h]
  have l : ContDiff ℝ ∞ (lead t w k) := (h.comp (foot_smooth t w)).sub (beam_smooth h t w w)
  exact ((response_int c l e ix iy ij).add (integrable_finsetSum _ fun i _ =>
    response_int c (beam_smooth h t w (coord i)) (cross (coord i) e) iy ix.neg ig)).add
    (gauss_int c (beam_smooth h t w e) ix ir)

theorem ray_identity
    (c : IsCompact D) (b : closedBall a (R+t) ⊆ D)
    (ex : Evolution t D X Y J 0 U) (ey : Evolution t D Y (-X) G 0 V)
    (gx : Gauss t D X ρ) (ix : Integrable X (tube t D)) (iy : Integrable Y (tube t D))
    (ij : Integrable J (tube t D)) (ig : Integrable G (tube t D)) (ir : Integrable ρ (tube t D))
    (h : ContDiff ℝ ∞ k) (s : tsupport k ⊆ ball a R) (w : Ray) (e : Space) :
    (∫ x, k x * ⟪U x,e⟫) =
    ∫ x, waveError k x.snd (t-x.fst) w * ⟪X x,e⟫ + source J G ρ e k t w x ∂tube t D := by
  have l := lead_test h b s w
  have m := beam_test h b s w
  have i (j : Fin 3) (_ : j ∈ Finset.univ) :=
    response_int c (m (coord j)).smooth (cross (coord j) e) iy ix.neg ig
  have n (j : Fin 3) : (∫ x in sectionSet t D,
      response Y (-X) G (cross (coord j) e) (beam t w k (coord j)) x) = 0 := by
    rw [← ey _ (m (coord j)) _]
    simp [beam,face]
  simp_rw [← reduction (Y:=Y) h]
  erw [integral_add ((response_int c l.smooth e ix iy ij).add (integrable_finsetSum _ i))
        (gauss_int c (m e).smooth ix ir),
    integral_add (response_int c l.smooth e ix iy ij) (integrable_finsetSum _ i),
    integral_finsetSum _ i]
  unfold tube
  simp_rw [n,gx _ (m e),← ex _ l e]
  simp [lead,beam,foot,face]

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
