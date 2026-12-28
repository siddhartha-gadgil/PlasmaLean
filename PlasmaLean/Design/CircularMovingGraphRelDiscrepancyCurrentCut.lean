/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancySignedMaxwell

/-! # Compatibility of the cutoff and subtraction with both charge moments -/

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

variable {X' Y' J' : Spacetime → Space} {ρ' : Spacetime → ℝ}
    {A' B' U' V' : Space → Space} {F' : Fin 6 → XP → ℝ} {χ : Space → ℝ}

theorem density_cut (χ : Space → ℝ) (q : Fin 6 → ℝ) (L : ℝ) (F : Slots ℝ) :
    densityOf q L (restrictSlots χ F) = cut χ (densityOf q L F) := by
  funext x
  simp only [densityOf,cut,restrictSlots,smul_eq_mul,mul_assoc,integral_const_mul,Finset.mul_sum]

theorem current_cut (χ : Space → ℝ) (m q : Fin 6 → ℝ) (L : ℝ) (F : Slots ℝ) :
    currentOf m q L (restrictSlots χ F) = cut χ (currentOf m q L F) := by
  funext x
  simp only [currentOf,cut,restrictSlots,smul_eq_mul,mul_smul,integral_smul,Finset.smul_sum]

theorem density_sub (f : FinitePhase t L D F) (g : FinitePhase t L D F') (q : Fin 6 → ℝ) :
    (densityOf q L F - densityOf q L F') =ᵐ[tube t D] densityOf q L (F-F') := by
  filter_upwards [ae_all_iff.mpr fun i => (f i).prod_right_ae,
    ae_all_iff.mpr fun i => (g i).prod_right_ae] with x u v
  simp only [Pi.sub_apply,densityOf,sub_mul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    (integral_sub ((u i).mul_const _) ((v i).mul_const _)).symm

theorem current_sub (f : FinitePhase t L D F) (g : FinitePhase t L D F')
    (pm : ∀ i, 0 < m i) (q : Fin 6 → ℝ) :
    (currentOf m q L F - currentOf m q L F') =ᵐ[tube t D] currentOf m q L (F-F') := by
  filter_upwards [ae_all_iff.mpr fun i => (momentum_int f pm q i).prod_right_ae,
    ae_all_iff.mpr fun i => (momentum_int g pm q i).prod_right_ae] with x u v
  simp only [Pi.sub_apply,currentOf,sub_smul,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => (integral_sub (u i) (v i)).symm

theorem cut_ae {E : Type} [SMul ℝ E] {X Y : Spacetime → E}
    (χ : Space → ℝ) (h : X =ᵐ[tube t D] Y) :
    cut χ X =ᵐ[tube t D] cut χ Y :=
  h.mono fun _ b => by rw [cut,cut,b]

theorem cut_integrable (c : IsCompact D) (h : Continuous χ)
    (f : Integrable X (tube t D)) : Integrable (cut χ X) (tube t D) := by
  have m : Continuous (fun x : Spacetime => χ x.snd) := by fun_prop
  obtain ⟨M,l⟩ := section_bound c t m
  exact f.bdd_smul M m.aestronglyMeasurable l

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
