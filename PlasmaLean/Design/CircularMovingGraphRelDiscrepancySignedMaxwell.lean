/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyMaxwellCut

/-! # Local Maxwell differences with the common launch removed -/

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

theorem Evolution.exchange (l : Evolution t D X Y J A U) (c : IsCompact D) (p : 0 ≤ t)
    (j : J =ᵐ[tube t D] J') (a : A =ᵐ[volume.restrict D] A') :
    Evolution t D X Y J' A' U := by
  intro φ h e
  have v : face A' e φ 0 = face A e φ 0 := by
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' c.measurableSet).mp a] with x hx
    by_cases u : x ∈ D
    · rw [hx u]
    rw [image_eq_zero_of_notMem_tsupport (h.support 0 (left_mem_Icc.mpr p) x u),
      zero_mul,zero_mul]
  rw [v,l φ h e]
  apply integral_congr_ae
  filter_upwards [j] with x hx
  rw [response,response,hx]

theorem Gauss.exchange (l : Gauss t D X ρ) (r : ρ =ᵐ[tube t D] ρ') :
    Gauss t D X ρ' := by
  intro φ h
  rw [← l φ h]
  apply integral_congr_ae
  filter_upwards [r] with x hx
  rw [gauss,gauss,hx]

structure Integrals (t : ℝ) (D : Set Space) (X Y : Spacetime → Space)
    (A B U V : Space → Space) : Prop where
  ele : Integrable X (tube t D)
  mag : Integrable Y (tube t D)
  initE : IntegrableOn A D
  initB : IntegrableOn B D
  lastE : IntegrableOn U D
  lastB : IntegrableOn V D

theorem Laws.sub (l : Laws t D X Y J ρ A B U V) (l' : Laws t D X' Y' J' ρ' A' B' U' V')
    (c : IsCompact D) (p : 0 ≤ t)
    (a : Integrals t D X Y A B U V) (a' : Integrals t D X' Y' A' B' U' V')
    (j : Integrable J (tube t D)) (j' : Integrable J' (tube t D))
    (r : Integrable ρ (tube t D)) (r' : Integrable ρ' (tube t D)) :
    Laws t D (X-X') (Y-Y') (J-J') (ρ-ρ') (A-A') (B-B') (U-U') (V-V') := by
  have h := Evolution.sub c p a.initB a'.initB a.lastB a'.lastB a.mag a'.mag a.ele.neg a'.ele.neg
    (integrable_zero _ _ _) (integrable_zero _ _ _) l.faraday l'.faraday
  rw [sub_zero,show -X - -X' = -(X-X') by abel] at h
  have z := Gauss.sub c a.mag a'.mag (integrable_zero _ _ _) (integrable_zero _ _ _)
    l.magnetic l'.magnetic
  rw [sub_zero] at z
  exact ⟨Evolution.sub c p a.initE a'.initE a.lastE a'.lastE a.ele a'.ele a.mag a'.mag j j'
    l.ampere l'.ampere,h,Gauss.sub c a.ele a'.ele r r' l.charge l'.charge,z⟩

theorem Laws.cutoff (l : Laws t D X Y J ρ A B U V) (h : ContDiff ℝ ∞ χ)
    (a : ∀ᵐ x ∂tube t D, Outside χ X x) (b : ∀ᵐ x ∂tube t D, Outside χ Y x) :
    Laws t D (cut χ X) (cut χ Y) (cut χ J) (cut χ ρ)
      (trim χ A) (trim χ B) (trim χ U) (trim χ V) := by
  have n : ∀ᵐ x ∂tube t D, Outside χ (-X) x :=
    a.mono fun x e v => by rw [Pi.neg_apply,e v,neg_zero]
  have f := l.faraday.cutoff h n
  have v := l.magnetic.cutoff h b
  rw [cut_neg,show cut χ (0 : Spacetime → Space) = 0 by ext; simp [cut]] at f
  rw [show cut χ (0 : Spacetime → ℝ) = 0 by ext; simp [cut]] at v
  exact ⟨l.ampere.cutoff h b,f,l.charge.cutoff h a,v⟩

end Maxwell

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays
