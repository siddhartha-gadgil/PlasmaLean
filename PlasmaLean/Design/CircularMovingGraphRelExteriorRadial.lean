/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelExteriorPath

/-! # Local Kato inequality on arbitrary prefixes with prescribed forces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
open Fields MeasureTheory Set Filter Topology Flight Flight.Species MaxwellGroup Metric
open scoped RealInnerProductSpace ContDiff NNReal ENNReal

open RelJump
variable {q m : Fin 6 → ℝ} {T ρ M N P R δ : ℝ} {G : ℝ → Cell → Cell}
    {a : Source q T ρ M N P G} {rate : Fin 6 → ℝ → ℝ} {h : ∀ i, Measurable (rate i)}
    {pm : ∀ i, 0 < m i} {D H : Flight.Field}
    {x₀ : Total} {f : ℝ → Total}
    {φ χ : Weight}


abbrev Profile := Fin 6 → ℝ × Space → ℝ

def value (Y : Profile) (t : ℝ) (y : Species.Momentum) := Y y.1 (t,y.2)

def dt (Y : Profile) (t : ℝ) (y : Species.Momentum) := fderiv ℝ (Y y.1) (t,y.2) (1,0)

def electric (Y : Profile) (q : Fin 6 → ℝ) (t : ℝ) (E : Space) (y : Species.Momentum) :=
  fderiv ℝ (Y y.1) (t,y.2) (0,q y.1 • E)

variable {Y : Profile} {t : ℝ} {x : Space}

def Radial (Y : Profile) := ∀ i t p v, ‖p‖ = ‖v‖ → Y i (t,p) = Y i (t,v)

def Matches (χ : Weight) (Y : Profile) (t : ℝ) (x : Space) :=
  ∀ i p, χ i =ᶠ[𝓝 (t,x,p)] (fun z => Y i (z.1,z.2.2))

theorem radial_derivative (c : ∀ i, ContDiff ℝ 1 (Y i)) (r : Radial Y)
    (i : Fin 6) (t : ℝ) (p v : Space) (h : ⟪p,v⟫ = 0) :
    fderiv ℝ (Y i) (t,p) (0,v) = 0 := by
  have e : (fun s : ℝ => Y i (t,p + s • v)) = fun s : ℝ => Y i (t,p + s • (-v)) := by
    funext s
    apply r
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [norm_add_sq_real,real_inner_smul_right,h]
  have g (w : Space) := ((c i).differentiable one_ne_zero
    (t,p + (0:ℝ) • w)).hasFDerivAt.comp_hasDerivAt (0:ℝ)
      ((hasDerivAt_const (0:ℝ) t).prodMk
        (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add p))
  have a := g v
  have b := g (-v)
  simp only [Function.comp_def,one_smul,zero_smul,add_zero,e] at a
  simp only [Function.comp_def,one_smul,zero_smul,add_zero] at b
  have u := a.unique b
  rw [show ((0,-v):ℝ × Space) = -(0,v) by simp,map_neg] at u
  linarith

theorem Matches.stream_eq (m q : Fin 6 → ℝ) (D H : Flight.Field)
    (c : ∀ i, ContDiff ℝ 1 (Y i)) (r : Radial Y)
    (e : Matches χ Y t x) (y : Species.Momentum) :
    eval (stream m q D H χ) t (x,y) = dt Y t y + electric Y q t (D.val t x) y := by
  let p := y.2
  let v := cross (Average.V (m y.1) p) (H.val t x)
  have orth : ⟪p,v⟫ = 0 := by
    unfold v Average.V
    rw [← crossBilinear_apply,map_smul,smul_apply,
      real_inner_smul_right,crossBilinear_apply,inner_cross_left_self,mul_zero]
  have z := radial_derivative c r y.1 t p v orth
  have a := ((c y.1).differentiable one_ne_zero (t,p)).hasFDerivAt.comp (t,x,p)
    ((ContinuousLinearMap.fst ℝ ℝ Point).hasFDerivAt.prodMk
      (((ContinuousLinearMap.snd ℝ Space Space).comp
        (ContinuousLinearMap.snd ℝ ℝ Point)).hasFDerivAt))
  unfold eval stream
  dsimp only
  rw [(e y.1 p).fderiv_eq]
  erw [a.fderiv]
  change fderiv ℝ (Y y.1) (t,p) (1,q y.1 • (D.val t x + v)) = _
  rw [show ((1,q y.1 • (D.val t x + v)):ℝ × Space) =
    (1,0)+(0,q y.1 • D.val t x)+q y.1 • (0,v) by ext <;> simp [smul_add],
    map_add,map_add,map_smul,z,smul_zero,add_zero]
  rfl

end PlasmaLean.Circular.Construction.Flow.Persist.Bath.Burn.Rel.Mild.Pulse.Exterior
