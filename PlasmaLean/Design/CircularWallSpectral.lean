/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularWallSymbolBound

/-! # Directional and mean tests suffice for the two spectral estimates -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist
open Metric

def LowTests (T : FaceTest) (ω A : ℝ) (S : Finset FaceMode) :=
  ‖T (fun _ => 1)‖^2 ≤ A ∧
  ∀ k ∈ S, ‖T (faceDx (faceWave k) (ω,1))‖^2 ≤ A

theorem low_symbol {T : FaceTest} {ω A : ℝ} {S : Finset FaceMode}
    (h : LowTests T ω A S) :
    ‖T (faceWave (0,0))‖^2 ≤ A ∧
      ∀ k ∈ S, ((k.1:ℝ)*ω+k.2)^2 * ‖T (faceWave k)‖^2 ≤ A := by
  have e : faceWave (0,0) = fun _ => 1 := by
    funext q
    simp [faceWave,CoilControl.Newton.wave,phaseK_apply]
  refine ⟨by rw [e]; exact h.1,?_⟩
  intro k hk
  have eq : faceDx (faceWave k) (ω,1) =
      (Complex.I * (((k.1:ℝ)*ω+k.2 : ℝ):ℂ)) • faceWave k := by
    funext q
    simp [faceDx,faceWave_deriv]
  have b := h.2 k hk
  rw [eq,map_smul,smul_eq_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs] at b
  exact b

def SurfaceTests (T : FaceTest) (K X Y : Map3) (C E D F r : ℝ) :=
  HasSum (fun k => ‖T (faceWave k)‖^2) D ∧
  (∀ φ, Continuous φ → ‖T φ‖^2 ≤ D*faceCost φ) ∧
  PhysicalTest T K X C E F r ∧ PhysicalTest T K Y C E F r

theorem WallFrame.spectral {R z : ℝ → ℝ → ℝ} {X Y : Space → Space} {C : ℝ}
    (h : WallFrame (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z))
    (emb : EmbeddedTorus R z) (ak : AnalyticOnNhd ℝ (torusMap R z) univ)
    (ax : AnalyticOnNhd ℝ (X ∘ torusMap R z) univ)
    (ay : AnalyticOnNhd ℝ (Y ∘ torusMap R z) univ) (pc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : FaceTest) (E D F r ω A : ℝ) (S : Finset FaceMode),
    0 ≤ E → 0 ≤ D → 0 ≤ F → 0 < r →
    SurfaceTests T (torusMap R z) (X ∘ torusMap R z) (Y ∘ torusMap R z) C E D F r →
    LowTests T ω A S → TestedModes (fun k => T (faceWave k)) ω D (K*(E+F/r+D)) A S := by
  obtain ⟨a,pa,x⟩ := h.symbol emb ak ax ay pc (1,0)
  obtain ⟨b,pb,y⟩ := h.symbol emb ak ax ay pc (0,1)
  refine ⟨a+b,by positivity,?_⟩
  rintro T E D F r ω A S pe pd pf pr ⟨sum,dual,l,m⟩ low
  refine ⟨sum,?_,?_,low_symbol low⟩
  · intro s g
    have u := x T E D F r pe pd pf pr dual l m s g
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,add_zero] at u
    apply u.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right pb.le) (by positivity)) (faceBudget_nonneg s g)
  · intro s g
    have u := y T E D F r pe pd pf pr dual l m s g
    simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,zero_add] at u
    apply u.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left pa.le) (by positivity)) (faceBudget_nonneg s g)

end Persist

end PlasmaLean.Circular.Construction.Flow
