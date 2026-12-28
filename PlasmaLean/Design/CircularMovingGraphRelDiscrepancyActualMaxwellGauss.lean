/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelDiscrepancyActualMaxwellGradient

/-! # Gauss constraints from a terminal-zero primitive and continuity -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
open Fields MeasureTheory Set Filter Topology Real Metric Planar
open Flight Flight.Species Rel.Kernel Kernel.Local.Reaction
open Average (Spacetime)
open MaxwellGroup MaxwellGroup.Kirchhoff
open Sample Transport
open scoped RealInnerProductSpace ContDiff ENNReal

variable {t : ℝ} {D : Set Space} {φ ψ : ℝ × Space → ℝ} {ρ : Spacetime → ℝ}
    {E B J : Spacetime → Space} {E₀ Eₜ : Space → Space} {X Y : Reader} {P : Put}

def Solenoidal (D : Set Space) (A : Space → Space) :=
  ∀ f : Space → ℝ, ContDiff ℝ 2 f → (∀ x ∉ D, f x = 0) → (∫ x, ⟪A x,gradient f x⟫) = 0

theorem zero_solenoidal (D : Set Space) : Solenoidal D 0 :=
  fun _ _ _ => by simp

theorem zero_conserved (t : ℝ) (D : Set Space) : Conserved t D 0 0 := by
  intro ψ _ _ _ _
  have e : balance ψ 0 0 = 0 := by
    funext x
    exact map_zero (fderiv ℝ ψ (x.fst,x.snd))
  rw [e]
  exact ⟨integrable_zero _ _ _,by simp⟩

private theorem gradient_off (d : IsCompact D) (m : Compact t D φ)
    (c : ContDiff ℝ 2 ψ) (o : ∀ s ∈ Icc 0 t, ∀ x ∉ D, ψ (s,x) = 0)
    (h : ∀ s ∈ Icc 0 t, ∀ x, dt ψ (s,x) = φ (s,x)) :
    ∀ s ∈ Icc 0 t, ∀ x ∉ D, grad ψ (s,x) = 0 ∧ dt (grad ψ) (s,x) = 0 := by
  intro s hs x hx
  have u : (fun y => ψ (s,y)) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [d.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact o s hs y hy
  constructor
  · rw [show grad ψ (s,x) = gradient (fun y => ψ (s,y)) x from
      congrFun (grad_slice (c.of_le (by norm_num)) s) x,gradient,u.fderiv_eq,fderiv_const_apply]
    exact map_zero _
  rw [commute_slice c (m.smooth.of_le (by simp)) s (h s hs),grad,Function.comp_apply,
    fderiv_of_notMem_tsupport ℝ (m.support s hs x hx),map_zero]

private theorem gradient_action (c : ContDiff ℝ 2 ψ) (d : ContDiff ℝ 1 φ)
    (h : ∀ s ∈ Icc 0 t, ∀ x, dt ψ (s,x) = φ (s,x)) (z : Spacetime) (a : z.fst ∈ Icc 0 t) :
    gauss E ρ φ z - balance ψ ρ J z = action (grad ψ) z.fst z.snd (E z) (B z) (J z) := by
  have w : (ρ z,J z) = ρ z • ((1:ℝ),(0:Space)) + (0,J z) := by simp
  rw [action,curl_free c,inner_zero_right,commute_slice c d z.fst (h _ a),grad_pair,grad_pair,
    gauss,balance,w,map_add,map_smul,smul_eq_mul]
  have u : fderiv ℝ ψ (z.fst,z.snd) (1,0) = φ (z.fst,z.snd) := h _ a _
  rw [u]
  ring

theorem Represents.gauss (r : Represents t D X Y E B J E₀ Eₜ)
    (a : Signed P X Y) (p : 0 ≤ t) (d : IsCompact D) (n : Solenoidal D E₀)
    (l : Conserved t D ρ J) (i : Integrable E (tube t D)) (j : Integrable ρ (tube t D)) :
    Gauss t D E ρ := by
  intro φ m
  obtain ⟨ψ,c,k,y,o,h⟩ := primitive d m
  obtain ⟨b,v⟩ := l ψ c k y o
  have q := gauss_int d m.smooth i j
  let F := fun z : Spacetime => action (grad ψ) z.fst z.snd (E z) (B z) (J z)
  have e : (Maxwell.gauss E ρ φ - balance ψ ρ J) =ᵐ[tube t D] F := by
    filter_upwards [ae_restrict_mem (section_meas t d.measurableSet)] with z hz
    exact gradient_action c (m.smooth.of_le (by simp)) h z (Ioo_subset_Icc_self hz.1)
  have s := r.transfer a p d (grad_cont c) (grad_k k) (gradient_off d m c o h)
    ((q.sub b).congr e) (fun _ => rfl)
  have z₀ : (∫ x, ⟪E₀ x,grad ψ (0,x)⟫) = 0 := by
    have u := n (fun x => ψ (0,x)) (c.comp₂ contDiff_const contDiff_id)
      (o _ (left_mem_Icc.mpr p))
    rw [← grad_slice (c.of_le (by norm_num))] at u
    exact u
  have z₁ : (∫ x, ⟪Eₜ x,grad ψ (t,x)⟫) = 0 := by
    have u := grad_slice (c.of_le (by norm_num)) t
    rw [funext y] at u
    apply integral_eq_zero_of_ae
    filter_upwards with x
    rw [show grad ψ (t,x) = 0 from (congrFun u x).trans (gradient_const x (0:ℝ)),inner_zero_right]
    rfl
  rw [z₀,z₁,sub_zero,← integral_congr_ae e] at s
  erw [integral_sub q b,v,sub_zero] at s
  exact s.symm

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Discrepancy.Rays.Maxwell.Actual
