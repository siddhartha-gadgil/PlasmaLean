/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltControlled

/-! # Initial and source terms for the corrected light ray -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse

open Fields MeasureTheory Set Filter Topology Metric Flight Flight.Species MaxwellGroup
open Average (Spacetime)
open Rel.Transfer Rel.Kernel.Local.Reaction
open PlasmaLean.Circular.Construction.Flow.Persist.Burn
open scoped NNReal ENNReal

namespace Retarded

open MaxwellGroup.Kirchhoff
open Average (V V_smooth)
open scoped RealInnerProductSpace ContDiff

namespace Tilt

open RelJump

open Tail

variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {D : Flight.Field}
    {x₀ : Total} {u₀ : MaxwellGroup.State} {u : History T} {f : ℝ → Total}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {A L C U V₀ H S J t : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {φ : Ray → Weight}

theorem Controlled.ray_cost (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    {g : Total} (bound : ∀ᵐ z ∂ν, ‖g z‖ ≤ C)
    (off : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → g z = 0)
    {s : ℝ} (ds : |t-s| ≤ S) (w : Ray) :
    |moment (rayTest K t w (multiplier m b w)) s g| ≤
      |S| * (6 * |C| * U + V₀ * probe A g K ((t-s) • (w:Space))) := by
  rw [moment,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine ((j.scale (abs_nonneg S)).split
    (Φ:=eval (rayTest K t w (multiplier m b w)) s)
    (a:=(t-s) • (w:Space)) ck.continuous hk nk bound off ?_).trans_eq (by ring)
  intro z nz hz
  simp only [eval,rayTest,multiplier,Real.norm_eq_abs,abs_mul]
  rw [mul_comm |t-s|,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (ds.trans (le_abs_self S))
    (test.bound z.2.1 w _ nz hz).1 (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)

theorem Controlled.start_cost (test : Controlled m rate δ L S t K b c φ d)
    (j : Majorant A U V₀ d) (cap : Budget r C H A L S J)
    (ck : ContDiff ℝ 1 K) (hk : HasCompactSupport K) (nk : (∫ x, |K x|) ≤ 1)
    (la : A ≤ L) (ht : t ∈ Icc 0 T) (w : Ray) :
    |moment (rayTest K t w (multiplier m b w)) 0 x₀| ≤
      |S| * (6 * |C| * U) := by
  have z : probe A x₀ K ((t-0) • (w:Space)) = 0 := by
    rw [probe_eq ck.continuous hk]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae cap.initial,
      ae_restrict_mem (MeasurableSet.univ.prod (slots_meas A).compl)] with z h hz
    simp [h (fun g => hz.2 ⟨mem_univ _,g⟩)]
  have o : ∀ᵐ z ∂ν, z.2.2 ∉ closedBall 0 L → x₀ z = 0 :=
    cap.initial.mono fun _ h j => h (fun p => j (closedBall_subset_closedBall la p))
  have u := test.ray_cost j ck hk nk cap.launch o (s:=0)
    (by rw [sub_zero,abs_of_nonneg ht.1]; exact ht.2.trans cap.caps.time) w
  rwa [z,mul_zero,add_zero] at u


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
