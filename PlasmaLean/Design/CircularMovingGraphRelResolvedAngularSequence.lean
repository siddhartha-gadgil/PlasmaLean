/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularPulse

/-! # The angular expansion holds along the complete approximating sequence -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
open Fields MeasureTheory Set Filter Topology Metric
open Bath.Burn Bath.Burn.Rel
open scoped NNReal ENNReal ContDiff RealInnerProductSpace

open Layer
namespace Matched

open Flight Flight.Species Kernel
open Rel.Mild Rel.Mild.Pulse
open RelJump
open scoped Classical
namespace Resolved.Angular

open Bath (Turn turn angularFactor angularStep turnLinear)

open Discrepancy.Exterior (Lift)
variable {r : Preparation} {c e R₀ C K : ℝ} {Ω : Set Space}
  {x : Zone r c 1} {W : Data} {α : Fin 6 → ℝ}
  {T ρ M N P L R : ℝ} {G : ℝ → Cell → Cell} {p : 0 ≤ T}
  {x₀ : Total} {u₀ : MaxwellGroup.State}
  {f : ℕ → ℝ → Total} {D : ℕ → Flight.Field}
  {κ : ℕ → MaxwellGroup.Kernel} {u : ℕ → MaxwellGroup.History T}
  {γ : ℕ → ℝ} {h : ∀ i : Fin 6, Measurable (fun r : ℝ => α i/r^3)}
  {a : ℕ → Source (charges e) T ρ M N P G}
  {C₀ : Phase → ℝ} {I : Space → Space}


/-- No quantitative relation between the field smoothing and the
regularized angular step is used. Every coefficient may vanish. -/
theorem expansion
    (l : SpatialLaunch x e R₀ C K Ω W) (hp : ∀ i, 0 ≤ α i)
    (r : ∀ n, Pulse (a n) h masses masses_pos (κ n) p (D n) (γ n) R x₀ u₀ (u n) (f n))
    (pd : ∀ n, 0 < γ n) (tend : Tendsto γ atTop (𝓝 0))
    (b : Lift L G) (long : 1 ≤ T)
    (a₀ : MemLp (⇑x₀) 2 ν) (h₀ : Truncated L x₀)
    (b₀ : ⇑x₀ =ᵐ[ν] launch x e W)
    (h₁ : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Icc (0:ℝ) 1, Truncated L (f n s))
    (c : MemLp C₀ 2 ν) (eq : ∀ n s, collision (a n) s x₀ =ᵐ[ν] C₀)
    (d : FieldLimit (fun n => E (κ n) p (u n)) (fun n => B (κ n) p (D n) (u n)) I)
    {η : ℝ} (y : 0 < η) :
    let rate := fun (i : Fin 6) (r : ℝ) => α i/r^3
    let X := angular x e W rate
    let Y := advect e 0 I (launch x e W)
    ∃ τ ∈ Ioc (0:ℝ) 1, ∀ t ∈ Ioc (0:ℝ) τ, ∀ᶠ n in atTop,
      Bound (t⁻¹ • (⇑(f n t) - X t) - (C₀ - Y)) η := by
  intro rate X Y
  obtain ⟨k,k₀,k₁⟩ := cost (q:=charges e) (T:=T) (ρ:=ρ) (M:=M) (N:=N) (P:=P) b
  have q : 0 < 8*k+20 := by positivity
  let δ := η/(8*k+20)
  have m : 0 < δ := div_pos y q

  have a₁ : MemLp Y 2 ν := (launch_test l).advect_mem _ continuous_zero d.1
  obtain ⟨ψ,w,ψ₀⟩ := dense_annulus (c.sub a₁) m
  obtain ⟨τ,t₀,g⟩ := d.prepare l hp m w pd tend
  obtain ⟨σ,s₀,j⟩ := small_time (4*k) zero_lt_one
  refine ⟨min τ σ,⟨lt_min t₀.1 s₀.1,(min_le_left ..).trans t₀.2⟩,?_⟩
  intro t ht
  have u₁ : t ∈ Ioc (0:ℝ) τ := ⟨ht.1,ht.2.trans (min_le_left ..)⟩
  have u₂ : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,u₁.2.trans t₀.2⟩
  have s : 4*t*k ≤ 1 :=
    (show 4*t*k = t*(4*k) by ring).trans_le (j t ⟨ht.1.le,ht.2.trans (min_le_right ..)⟩)
  obtain ⟨ε,pε,v₁,v₂,o⟩ := g t u₁
  filter_upwards [o,h₁] with n e z
  have trunc (s : ℝ) (hs : s ∈ Ioo (0:ℝ) t) :=
    z s (Ioo_subset_Icc_self (Ioo_subset_Ioo_right u₂.2 hs))
  have d₁ := approximate l hp w.toSmooth.test pε (r n) (pd n) k₁ k₀ a₀ h₀ b₀
    trunc (eq n) m u₂ (u₂.2.trans long) s ψ₀ v₁ v₂ e
  rwa [show (8*k+20)*δ = η from mul_div_cancel₀ _ q.ne'] at d₁

end Resolved.Angular

end Matched
end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
