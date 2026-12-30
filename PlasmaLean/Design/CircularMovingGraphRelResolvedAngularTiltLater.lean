/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltMajorants
public import PlasmaLean.Design.CircularMovingGraphRelResolvedAngularTiltFirst

/-! # The derivative along shortened rays has a uniformly priced residual -/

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
    {A L C U V₀ H S J t X Y ξ : ℝ} {K : Space → ℝ} {d : Space → ℝ}
    {b : Symbol} {c : Profile} {g : Kernel} {η θ : ℝ → ℝ}

theorem later_bound {k z s β n h S D : ℝ} (pc : |β| ≤ 2) (pn : |n| ≤ D)
    (r : |β*z-h| ≤ D) (ds : |s| ≤ S) :
    |k*(0+n) + k*β*(s*z-n) - s*k*h| ≤ |k| * ((3+|S|)*D) := by
  have p := (abs_nonneg _).trans pn
  rw [show k*(0+n) + k*β*(s*z-n) - s*k*h = k*(n-β*n+s*(β*z-h)) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (abs_add_le ..).trans (le_trans (add_le_add (abs_sub ..) le_rfl) ?_)
  rw [abs_mul,abs_mul]
  linarith only [pn,mul_le_mul pc pn (abs_nonneg _) (by norm_num),
    mul_le_mul (ds.trans (le_abs_self _)) r (abs_nonneg _) (abs_nonneg _)]

theorem Control.later (a : Control m b rate A L S U V₀ δ g d η θ)
    (pm : ∀ i, 0 < m i) (x : Radius m b c A X) (y : Radius m b c L Y)
    (ck : Continuous K) (t : ℝ) (hξ : ξ ∈ Icc 0 S) :
    Controlled m rate δ L S (t-ξ) K (directed m g ξ) 0
      (fun w => change m g K t ξ w) (runningCap A X Y d η θ ξ) := by
  have u (i) (w : Ray) (p : Space) (n : p ≠ 0) (l : ‖p‖ ≤ L) :
      let Z := runningCap A X Y d η θ ξ p
      |g ξ i w p| ≤ Z ∧ ‖fderiv ℝ (g ξ i w) p‖ ≤ Z ∧
        |kappa (tangent m (directed m g ξ) i p) w| ≤ Z ∧
        |interiorError m rate δ g ξ i w p| ≤ Z := by
    obtain ⟨v,o,z,r⟩ := a.shift ξ hξ i w p n l
    dsimp only [runningCap]
    by_cases h : ‖p‖ ≤ A
    · simp only [h,↓reduceIte] at v o z r ⊢
      have j := le_mul_of_one_le_left ((abs_nonneg _).trans v) x.one
      exact ⟨v.trans j,z.trans j,x.move a.smooth ξ i w p h _ v o,r.trans j⟩
    simp only [h,↓reduceIte] at v o z r ⊢
    have j := le_mul_of_one_le_left ((abs_nonneg _).trans v) y.one
    exact ⟨v.trans j,z.trans j,y.move a.smooth ξ i w p l _ v o,r.trans j⟩
  refine ⟨directed_smooth pm a.smooth ξ,fun _ => continuous_const,
    change_family pm a.smooth ck t ξ,?_,?_⟩
  · intro i w p n hp
    rw [directed_normal pm]
    obtain ⟨i,j,k,_⟩ := u i w p n hp
    exact ⟨i,j,k⟩
  intro i w p n hp s ds z
  rw [directed_normal pm]
  obtain ⟨q,_,_,v⟩ := u i w p n hp
  exact later_bound (factor_bound pm i w p) q v ds


end Tilt
end Retarded
end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse
