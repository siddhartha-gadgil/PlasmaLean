/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingGraphWallSelect
public import PlasmaLean.Design.CircularMovingGraphWallPhysicalMinimum
public import PlasmaLean.Design.CircularMovingAreaEnergy

/-! # The conducting wall form for every compatible plasma motion -/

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

open PhaseData
open CoilControl CoilControl.SmoothBoundary
open Fields.QSRank
open scoped RealInnerProductSpace
namespace GraphMetric

open CurvedFace Frequency
open scoped ContDiff

variable {K W U V D : Set Space} {i o : CurvedFace} {Ψ : Space ≃ₜ Space}
    {l μ p q γ C : ℝ} {j : Jet K 0} {A B G F : Map3} {H X Y : Space → Space}
    {f g : Label}

/-- Two independent plasma motions with equal normal components at the
internal face. The external component can move freely. -/
structure PlasmaMotion (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (f g : Label) (X Y : Space → Space) : Prop where
  cx : ContDiff ℝ 1 X
  cy : ContDiff ℝ 1 Y
  first : ∀ q, ⟪X (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q
  inner : ∀ q, ⟪Y (movedPoint Ψ i q),movedNormal Ψ i q⟫ = f q
  outer : ∀ q, ⟪Y (movedPoint Ψ o q),movedNormal Ψ o q⟫ = g q

theorem PlasmaMotion.launch (d : PlasmaMotion i o Ψ f g X Y)
    (oo : o.Outward (core o.R o.z)) (op : IsOpen W)
    (gap : closure (Ψ '' core o.R o.z) ⊆ W) :
    ∃ Z, WallMotion i o Ψ W f g X Y Z := by
  let S := Ψ '' range o.toTestFace.map
  have cp : IsCompact S := o.emb.periodicTorus.isCompact_range_torusMap.image Ψ.continuous
  have inc : S ⊆ W := by
    apply Subset.trans _ gap
    rw [← Ψ.image_closure,o.closure_core_eq oo]
    exact image_mono subset_union_right
  obtain ⟨δ,pδ,hδ⟩ := cp.exists_cthickening_subset_open op inc
  obtain ⟨χ,smooth,_,supp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1)
    isOpen_thickening isClosed_cthickening
    (cthickening_subset_thickening' pδ (half_lt_self pδ) S)
  have sm : ContDiff ℝ 1 χ := by simpa using smooth
  refine ⟨χ • Y,d.cx,d.cy,sm.smul d.cy,?_,d.first,d.inner,d.outer,?_⟩
  · apply (tsupport_smul_subset_left χ Y).trans
    rw [tsupport,supp]
    exact (closure_minimal (thickening_subset_cthickening δ S) isClosed_cthickening).trans hδ
  intro q
  have m : movedPoint Ψ o q ∈ S := ⟨_,mem_range_self q,rfl⟩
  have e := (one _).mp (self_subset_cthickening _ m)
  simpa [e] using d.outer q

variable (v : TraceVacuum l j A B G F)

/-- The compression contribution to twice the ideal energy. -/
def wallCompression (X Y : Space → Space) (γ p q : ℝ) : ℝ :=
  γ * p * (∫ x in core v.R v.z, fieldDiv X x ^ 2) +
  γ * q * (∫ x in core v.S v.w \ core v.R v.z, fieldDiv Y x ^ 2)

/-- Twice the ideal energy in the fixed-wall model, including both
curvature jumps and the energy of the minimizing vacuum field. -/
def wallQuadratic (H : Space → Space) (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (W : Set Space) (f g : Label) (X Y T : Space → Space) (μ γ p q : ℝ) : ℝ :=
  μ⁻¹ * (wallMagnetic v W X Y T +
    Load.potential (normalJump (torusMap v.R v.z) (movedNormal Ψ i) v.F v.G) f +
    Load.potential (normalJump (torusMap v.S v.w) (movedNormal Ψ o) v.G (H+v.correction.Y)) g) +
  wallCompression v X Y γ p q

def WallResponse (H : Space → Space) (W : Set Space) (g : Label)
    (T : ShellL2 (W \ core v.S v.w)) : Prop :=
  WallVacuum.Least (W \ core v.S v.w)
    (fun a => -facePair (torusMap v.S v.w) (H+v.correction.Y) g a) T

/-- There are no constraints on Fourier modes of either displacement.
Zero energy implies vanishing of both heights, magnetic perturbations and
the pressure-weighted compression. Interior relabellings are allowed. -/
def WallStable (H : Space → Space) (i o : CurvedFace) (Ψ : Space ≃ₜ Space)
    (W : Set Space) (μ p q C : ℝ) : Prop :=
  ∀ f g X Y, PlasmaMotion i o Ψ f g X Y →
    (∃! T, WallResponse v H W g T) ∧
    ∀ T, WallResponse v H W g T → ∀ γ : ℝ, 0 ≤ γ →
      let Q := wallQuadratic v H i o Ψ W f g X Y T μ γ p q
      let E := wallMagnetic v W X Y T
      let P := wallCompression v X Y γ p q
      0 ≤ Q ∧ μ⁻¹ * (E/2 + weightedRow i f f + weightedRow o g g) + P ≤ Q ∧
      i.loadHalf f + o.loadHalf g ≤ C*(2*μ*Q) ∧
      (Q = 0 → f = 0 ∧ g = 0 ∧ E = 0 ∧ P = 0)

private theorem energy_consequences {E P Q a b : ℝ} (pm : 0 < μ)
    (pe : 0 ≤ E) (pp : 0 ≤ P) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (low : μ⁻¹*(E/2 + a + b) + P ≤ Q) :
    0 ≤ Q ∧ E ≤ 2*μ*Q ∧ (Q = 0 → a = 0 ∧ b = 0 ∧ E = 0 ∧ P = 0) := by
  have s := mul_le_mul_of_nonneg_left low pm.le
  rw [mul_add,← mul_assoc,mul_inv_cancel₀ pm.ne',one_mul] at s
  have u := mul_nonneg pm.le pp
  refine ⟨le_trans (by positivity) low,by linarith,?_⟩
  intro z
  rw [z,mul_zero] at s
  exact ⟨by linarith,by linarith,by linarith,(mul_eq_zero.mp
    (show μ * P = 0 by linarith)).resolve_left pm.ne'⟩

theorem wall_stable (pm : 0 < μ) (pp : 0 ≤ p) (pq : 0 ≤ q)
    (r : ReferenceStack i o l μ p q U V D)
    (axis : circle 0 ∈ core i.R i.z) (u : WallBuffer o K W) (reg : RegularMove Ψ)
    (mi : movedPoint Ψ i = torusMap v.R v.z) (mo : movedPoint Ψ o = torusMap v.S v.w)
    (ei : Ψ '' core i.R i.z = core v.R v.z) (eo : Ψ '' core o.R o.z = core v.S v.w)
    (gap : closure (core v.S v.w) ⊆ W)
    {Ω : Set Space} (vac : VacuumField Ω H) (sub : K ⊆ Ω) (ej : j = jet K 0 H)
    (pc : 0 < C) (lower : WallLower v H i o Ψ W C) : WallStable v H i o Ψ W μ p q C := by
  intro f g X Y d
  obtain ⟨Z,dz⟩ := d.launch r.oo u.op (by rw [eo]; exact gap)
  obtain ⟨cf,pf,cg,pg⟩ := dz.labels reg
  obtain ⟨T,⟨lt,le,half⟩,_⟩ := wall_minimum v r axis reg mi mo ei eo
    u.op u.cp u.inside gap vac sub ej lower dz
  have uniq : ∃! T, WallResponse v H W g T :=
    lt.1.unique (u.cp.of_isClosed_subset isClosed_closure (closure_mono sdiff_subset))
  refine ⟨uniq,?_⟩
  intro R lr γ hγ
  rw [uniq.unique lr lt]
  intro Q E P
  have low : μ⁻¹*(E/2 + weightedRow i f f + weightedRow o g g) + P ≤ Q :=
    add_le_add_left (mul_le_mul_of_nonneg_left le (inv_nonneg.mpr pm.le)) P
  have pe : 0 ≤ E := by dsimp [E,wallMagnetic,Load.energy]; positivity
  have pos : 0 ≤ P := by dsimp [P,wallCompression]; positivity
  obtain ⟨a,b,z⟩ := energy_consequences pm pe pos (weightedRow_nonneg i f)
    (weightedRow_nonneg o g) low
  refine ⟨a,low,half.trans (mul_le_mul_of_nonneg_left b pc.le),?_⟩
  intro h
  obtain ⟨x,y,w⟩ := z h
  exact ⟨weightedRow_definite i cf.continuous pf x,weightedRow_definite o cg.continuous pg y,w⟩

end GraphMetric
end Persist
end PlasmaLean.Circular.Construction.Flow
