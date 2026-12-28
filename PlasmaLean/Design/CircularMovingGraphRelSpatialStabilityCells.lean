/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module
public import PlasmaLean.Design.CircularMovingGraphRelSpatialStabilityAtTime

/-! # L² control of the momentum-integrated cell discrepancy -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric

open Bath.Burn Bath.Burn.Rel Rel.Mild CoilControl
open Fields MeasureTheory Set Filter Topology Metric MaxwellGroup Flight Flight.Species RelJump
open Average (Spacetime)
open Rel.Kernel.Local.Reaction (Parameters)
open Rel.Transfer (Sensors)
open scoped NNReal ENNReal RealInnerProductSpace ContDiff
open Pulse.Discrepancy.Exterior Pulse.Exterior RelBackground Column
open Pulse.Discrepancy Pulse.Transport Column.Sheet Planar
open PlanarCap Rel.Kernel.Local.Reaction
open Pulse.Discrepancy.Comparison Column.Change
open Pulse.Discrepancy.Rays

variable {tol : ℝ}

variable {K : Set Space} {l : ℝ} {j : Jet K 0} {A₀ B₀ D₀ E₀ : AnglePoint → Space}
    {a : Rel.Kernel.Preparation} {c : ℝ} {H : Space → Space}
    {v : TraceVacuum l j A₀ B₀ D₀ E₀} {x : Rel.Kernel.Zone a c 1} {y : Rel.Kernel.Zone a c 0.9}
    {e T P₀ R N Q L : ℝ} {p : 0 ≤ T} {P : Parameters}
    {rate : Fin 6 → ℝ → ℝ}
    {i o : CurvedFace} {Ψ : Space ≃ₜ Space} {U V A W : Set Space}
    {μ p₁ p₂ β C₁ : ℝ} {M P' : ℝ} {I O : Set Space}
    {s : Sensors} {Λ : ℝ} {b : Space}
    {Y : Pulse.Exterior.Profile} {V' : ℝ → Cell}
    {u : ℝ → Space → Cell}

open Pulse SheetRun


namespace Stability

variable {d : CompleteRun v H x y e T p P P₀ R N Q L s rate Λ tol}

variable {pt : (0:ℝ) ≤ 10}
    {r : CompleteRun v H x y e 10 pt P P₀ R N Q L s rate Λ tol}
    {d J : ℝ}

theorem cell_norm {u : Cell} {f : Species.Momentum → ℝ}
    (h : ⇑u =ᵐ[Species.μ] f) (off : ∀ᵐ y ∂Species.μ, y ∉ allSlots L → u y = 0)
    (i : IntegrableOn (fun y => (f y)^2) (allSlots L) Species.μ) :
    ‖u‖^2 ≤ Species.μ.real (allSlots L) * ∫ y in allSlots L, (f y)^2 ∂Species.μ := by
  let σ := Species.μ.restrict (allSlots L)
  have : IsFiniteMeasure σ := by
    constructor
    unfold σ
    rw [Measure.restrict_apply_univ]
    exact (allSlots_finite L).lt_top
  have mf : AEStronglyMeasurable f σ :=
    ((Lp.stronglyMeasurable u).aestronglyMeasurable).congr (ae_restrict_of_ae h)
  have m := (memLp_two_iff_integrable_sq mf).mpr i
  have j := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (show MemLp (fun _ => (1:ℝ)) 2 σ from memLp_const _) m.norm
  have q : ‖u‖ = ∫ y, ‖f y‖ ∂σ := by
    rw [L1.norm_eq_integral_norm,← setIntegral_eq_integral_of_ae_compl_eq_zero
      (s:=allSlots L) (by filter_upwards [off] with y hy a; rw [hy a,norm_zero])]
    exact integral_congr_ae ((ae_restrict_of_ae h).mono fun _ e => congrArg norm e)
  rw [q]
  simpa only [σ,one_mul,Real.norm_eq_abs,sq_abs,one_pow,setIntegral_const,smul_eq_mul,
    mul_one] using j

/-- A norm on complete momentum cells controls all Lipschitz readouts,
even those that depend on several species simultaneously. -/
def CellsClose (u : ℝ → Space → Cell) (V : ℝ → Cell) (D : Set Space)
    (t B : ℝ) : Prop :=
  IntegrableOn (fun z => ‖u t z - V t‖^2) D ∧
  (∫ z in D, ‖u t z - V t‖^2) ≤ B

theorem AtTime.cells {D : Set Space} {B t : ℝ} (h : AtTime u Y D L B t)
    (ref : ReferenceCell a s P 10 L Y V') (fd : volume D ≠ ⊤)
    (tr : Traced r u) (ht : t ∈ Icc 0 10) :
    CellsClose u V' D t (Species.μ.real (allSlots L)*B) := by
  obtain ⟨f,m,e,g⟩ := h
  have j := (m.restrict (D ×ˢ allSlots L)).sub (homogeneous_lp ref fd t)
  have i := (memLp_two_iff_integrable_sq j.aestronglyMeasurable).mp j
  change Integrable (fun z => (f z - homogeneous Y t z)^2) (slabMeasure D L) at i
  have a : slabMeasure D L = (volume.restrict D).prod (Species.μ.restrict (allSlots L)) :=
    (Measure.prod_restrict _ _).symm
  rw [a] at i g
  rw [integral_prod _ i] at g
  let M := Species.μ.real (allSlots L)
  have k : ∀ᵐ x ∂volume.restrict D, ‖u t x - V' t‖^2 ≤
      M * (∫ y in allSlots L, (f (x,y) - homogeneous Y t (x,y))^2 ∂Species.μ) := by
    filter_upwards [ae_restrict_of_ae e,i.prod_right_ae] with x hx jx
    apply cell_norm (f:=fun y => f (x,y) - homogeneous Y t (x,y)) _ _ jx
    · filter_upwards [Lp.coeFn_sub (u t x) (V' t),hx,ref.agrees _ ht] with y a b c
      rw [a,Pi.sub_apply,b,c]; rfl
    filter_upwards [Lp.coeFn_sub (u t x) (V' t),tr.support t x,ref.cap _ ht] with y a b c l
    have n : y.2 ∉ closedBall (0:Space) L := fun j => l ⟨mem_univ _,j⟩
    rw [a,Pi.sub_apply,b n,c n,sub_self]
  have mg := i.integral_prod_left.const_mul M
  have sm : StronglyMeasurable (u t) :=
    tr.meas.comp_measurable (measurable_const.prodMk measurable_id)
  have ju : IntegrableOn (fun x => ‖u t x - V' t‖^2) D := by
    refine mg.mono' ((sm.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable ?_
    filter_upwards [k] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨ju,(integral_mono_ae ju mg k).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left g ENNReal.toReal_nonneg

end Stability

end PlasmaLean.Circular.Construction.Flow.Persist.GraphMetric
