/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakResponse
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityPeakMomentum

/-! # Uniform timelike traces of displaced Maxwell error terms -/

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

namespace Timelike

open Tail

variable {m q : Fin 6 → ℝ} {b : Symbol} {c : Profile}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field} {T t s A C L S X U J : ℝ}
    {K : Space → ℝ} {k : MaxwellGroup.Kernel} {p : 0 ≤ T} {u : History T}
    {F : Space × ℝ → ℝ} {f : ℝ → Total} {g : Total} {y : Space}
    {rate : Fin 6 → ℝ → ℝ}

variable {ρ M N P R δ d : ℝ} {G : ℝ → Cell → Cell} {a : Source q T ρ M N P G}
    {h : ∀ i, Measurable (rate i)} {x₀ : Total} {u₀ : MaxwellGroup.State}
    {r : Pulse a h m pm k p D δ R x₀ u₀ u f}
    {K' : Space → ℝ}


variable {v : ℝ≥0} {γ : ℝ → Space} {ε τ : ℝ}

theorem Control.doubled (a : Control F X) (unit : k.UnitAt ε) (pt : 0 ≤ t) (x : Space) :
    spread (doubled k x) F t = filtered (doubled k 0) F x t := by
  rw [(a.cones (doubled_test unit x).int pt).2,← integral_add_left_eq_self _ x]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [doubled_translation])

theorem corridor (unit : k.UnitAt ε) (l : ε ≤ 1) (a : LipschitzWith v γ) (p : v < 1)
    (z : Space) (nz : doubled k 0 z ≠ 0) (t : ℝ) (ht : t ∈ Ioc (0:ℝ) τ) :
    ball (γ t+z) t ⊆ ball (γ 0) (2*τ+3) := by
  intro y hy
  have zz : ‖z‖ < 3 := by
    apply lt_of_not_ge
    intro h
    exact nz (by simpa using doubled_radius (x:=z) (y:=0) (b:=0) unit l (by simp) h)
  have s := a.dist_le_mul t 0
  rw [Real.dist_eq,sub_zero,abs_of_pos ht.1] at s
  have w : dist (γ t) (γ 0) ≤ t := s.trans
    (mul_le_of_le_one_left ht.1.le (by exact_mod_cast p.le))
  have q := dist_triangle (γ t+z) (γ t) (γ 0)
  rw [dist_eq_norm (γ t+z) (γ t),add_sub_cancel_left] at q
  rw [mem_ball] at hy ⊢
  apply (dist_triangle y (γ t+z) _).trans_lt
  linarith only [q,hy,ht.2,w,zz]

def bulk (F : Space × ℝ → ℝ) (x : Space) (τ : ℝ) :=
  ∫ y in ball x (2*τ+3), ∫ s in Ioc (0:ℝ) τ, F (y,s)

/-- The cutoff-dependent coefficient is paid with a smaller bulk tolerance.
No smallness of the path's acceleration is imposed. -/
theorem spread_small (p : v < 1) (pt : 0 ≤ τ) (X W : ℝ) (pw : 0 ≤ W) :
    ∃ η > 0, ∀ {k : MaxwellGroup.Kernel} {ε : ℝ}, k.UnitAt ε → ε ≤ 1 →
      ∀ {F : Space × ℝ → ℝ}, Control F X → ∀ {γ : ℝ → Space}, LipschitzWith v γ →
      bulk F (γ 0) τ ≤ η →
      IntegrableOn (fun t => spread (doubled k (γ t)) F t) (Ioc (0:ℝ) τ) ∧
      W * (∫ t in Ioc (0:ℝ) τ, spread (doubled k (γ t)) F t) ≤ 1 := by
  obtain ⟨η,r,j⟩ := trace_uniform p pt X (show 0 < 1/(W+1) by positivity)
  refine ⟨η,r,?_⟩
  intro k ε unit l F a γ g b
  obtain ⟨ck,hk,nk⟩ := doubled_ok k unit 0
  have i : Integrable (doubled k 0) := ck.continuous.integrable_of_hasCompactSupport hk
  have d : (fun t => spread (doubled k (γ t)) F t) =ᵐ[volume.restrict (Ioc 0 τ)]
      fun t => filtered (doubled k 0) F (γ t) t :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht => a.doubled unit ht.1.le _
  refine ⟨(filtered_int (T:=τ) g a.meas a.bound i).integral_prod_left.congr d.symm,?_⟩
  rw [integral_congr_ae d]
  have h := j g a.meas a.bound i nk measure_ball_lt_top.ne (corridor unit l g p) b
  refine (mul_le_mul_of_nonneg_left h.le pw).trans ?_
  rw [← mul_div_assoc,mul_one]
  exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one)

end Timelike
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
