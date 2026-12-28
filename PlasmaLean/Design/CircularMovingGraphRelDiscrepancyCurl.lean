/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyBeam

/-! # Curl and divergence reductions for the weak wave formula -/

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

theorem rotate_inner (X v e : Space) : ⟪X,cross v e⟫ = ⟪v,cross e X⟫ := by
  simp [cross,cross_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_three]
  ring

theorem double_cross (v e X : Space) :
    cross (cross v e) (-X) = ⟪X,e⟫ • v - ⟪v,X⟫ • e := by
  ext i
  fin_cases i <;> simp [cross,cross_apply,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fin.sum_univ_three] <;> ring

def trace (H : Tensor) : ℝ := ∑ i, H (coord i) (coord i)

theorem trace_formula (H : Tensor) (e X : Space) :
    ∑ i, H (cross (cross (coord i) e) (-X)) (coord i) =
      ⟪X,e⟫ * trace H - H e X := by
  have u (v : Space) : H (cross (cross v e) (-X)) v =
      ⟪X,e⟫ * H v v - ⟪v,X⟫ * H e v := by
    rw [double_cross,map_sub,map_smul,map_smul]
    rfl
  simp_rw [u,Finset.sum_sub_distrib,← Finset.mul_sum,trace,expand_apply]

def two (l : Covector) (H : Tensor) (r : ℝ) (w e X Y G v : Space) :=
  ⟪Y,cross v e⟫ * (-l v + r * H w v) + r * H (cross (cross v e) (-X)) v -
    r * l v * ⟪G,cross v e⟫

theorem two_sum (l : Covector) (H : Tensor) (r : ℝ) (w e X Y G : Space) :
    ∑ i, two l H r w e X Y G (coord i) =
      -l (cross e Y) + r * H w (cross e Y) +
      r * (⟪X,e⟫ * trace H - H e X) - r * l (cross e G) := by
  have u (v : Space) : two l H r w e X Y G v =
      - (⟪v,cross e Y⟫ * l v) + r * (⟪v,cross e Y⟫ * H w v) +
      r * H (cross (cross v e) (-X)) v - r * (⟪v,cross e G⟫ * l v) := by
    rw [two,rotate_inner Y v e,rotate_inner G v e]
    ring
  simp_rw [u,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
    ← Finset.mul_sum,expand_apply,trace_formula]

theorem two_at (h : ContDiff ℝ ∞ k) (t : ℝ) (w e v : Space) (x : Spacetime) :
    response Y (-X) G (cross v e) (beam t w k v) x =
      two (fderiv ℝ k (foot t w (x.fst,x.snd)))
        (fderiv ℝ (fderiv ℝ k) (foot t w (x.fst,x.snd))) (t-x.fst) w e (X x) (Y x) (G x) v := by
  rw [response,beam_deriv h]
  rfl

def source (J G : Spacetime → Space) (ρ : Spacetime → ℝ) (e : Space) (k : Space → ℝ)
    (t : ℝ) (w : Space) (x : Spacetime) :=
  -k (foot t w (x.fst,x.snd)) * ⟪J x,e⟫ + (t-x.fst) *
    fderiv ℝ k (foot t w (x.fst,x.snd)) (ρ x • e + ⟪J x,e⟫ • w - cross e (G x))

theorem reduction (h : ContDiff ℝ ∞ k) (t : ℝ) (w : Ray) (e : Space) (x : Spacetime) :
    response X Y J e (lead t w k) x +
      (∑ i, response Y (-X) G (cross (coord i) e) (beam t w k (coord i)) x) +
      gauss X ρ (beam t w k e) x =
    waveError k x.snd (t-x.fst) w * ⟪X x,e⟫ + source J G ρ e k t w x := by
  simp_rw [two_at h,two_sum]
  rw [response,lead_deriv h,gauss,beam_deriv h,source,lead,beam,beam,along,along,
    waveError,trace]
  have s := (h.contDiffAt (x:=x.snd - (t-x.fst) • (w:Space))).isSymmSndFDerivAt (by simp)
  simp only [foot,second k h,map_sub,map_add,map_smul,smul_eq_mul]
  rw [s.eq (X x) e,s.eq (cross e (Y x)) (w:Space)]
  ring

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
