/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingPressureEstimates

/-! # Equilibrium from pressure estimates for the moving magnetic traces -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

namespace Persist.CurvedFace

variable (i : CurvedFace)

open CoilControl
open scoped RealInnerProductSpace

open PhaseData

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]



open SmoothBoundary

open TraceProduct

theorem estimated_equilibrium {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {h : V} (hp : 0 < μ) {l p q : ℝ} (pl : 0 < l)
    (t : TraceProduct E₁ Y₁) (u : TraceProduct E₂ Y₂)
    (a b : ((X₁ × X₂) × ℝ) × V → E₁) (d e : ((X₁ × X₂) × ℝ) × V → E₂)
    (ca : ContDiffAt ℝ 1 a (0,h)) (cb : ContDiffAt ℝ 1 b (0,h))
    (cd : ContDiffAt ℝ 1 d (0,h)) (ce : ContDiffAt ℝ 1 e (0,h))
    {H : Space → Space} (hh : (h : Jet K n) = jet K n H)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z)
    (o : CurvedFace) {O : Set Space} {T : Map3}
    {ξ β : ℝ} (mark : MarkedSeed T (o.X ∘ T) ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (op : IsOpen O) (sub : closure (i.annulus o) ⊆ O)
    (B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ)
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) (inj : Function.Injective B)
    (val₁ : X₁ → Label) (val₂ : X₂ → Label)
    (faithful₁ : ∀ x, val₁ x = 0 → x = 0) (faithful₂ : ∀ x, val₂ x = 0 → x = 0)
    (reg₁ : ∀ x, ContDiff ℝ 2 (val₁ x) ∧
      (∀ s t, val₁ x (s+2*π,t) = val₁ x (s,t)) ∧ ∀ s t, val₁ x (s,t+2*π) = val₁ x (s,t))
    (reg₂ : ∀ x, ContDiff ℝ 2 (val₂ x) ∧
      (∀ s t, val₂ x (s+2*π,t) = val₂ x (s,t)) ∧ ∀ s t, val₂ x (s,t+2*π) = val₂ x (s,t))
    (atZero : val₂ 0 = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (jump₁ : i.BaseJump l μ p q) (jump₂ : o.BaseJump l μ q 0)
    (ref₁ : t.Reference i a b (0,h)) (ref₂ : u.Reference o d e (0,h))
    (area : ∀ x y, B x y = l * (weightedRow i (val₁ x.1) (fun z => t.row z y.1) +
      weightedRow o (val₂ x.2) (fun z => u.row z y.2)))
    (shape : ∀ x : X₁ × X₂, ShapeDerivative i o (val₁ x.1) (val₂ x.2))
    (shellReg : ∀ x, ContDiffOn ℝ 2 (shape (x,0)).shell.Y O)
    (motion₁ : ∀ x, t.PressurePath i a b (shapePath h x) (val₁ x.1)
      (shape x).innerSide.Y (shape x).shell.Y)
    (motion₂ : ∀ x, u.PressurePath o d e (shapePath h x) (val₂ x.2)
      (shape x).shell.Y (shape x).outside.Y)
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    (realize : ∀ᶠ w : ((X₁ × X₂) × ℝ) × V in 𝓝 (0,h),
      ∀ (U : Set Space) (Y : Space → Space), K ⊆ U → VacuumField U Y →
      (w.2 : Jet K n) = jet K n Y →
      Nonempty (TraceVacuum l (w.2 : Jet K n)
        (fun r => t.field r (a w)) (fun r => t.field r (b w))
        (fun r => u.field r (d w)) (fun r => u.field r (e w))))
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    let F := fun w => (t.residual (μ*(p-q)/l^2) a b w,u.residual (μ*(q-0)/l^2) d e w)
    let L := shapePart F h
    let P := periodPart F h
    let D := incidentPart F h
    PressureEstimates L B →
    (∀ x, i.pressureResponse (val₁ x) (longitudeField + gradient f) = B (x,0) (P 1)) →
    (∀ (z : Frame K) (b : ShellL2 (core o.R o.z)ᶜ), o.WeakCorrection μ z.centre z.u z.v b →
      ∀ x, L x = 0 → o.pressureResponse (val₂ x.2) (dipole μ z.centre z.u z.v) -
        ⟪b,(shape x).finite.toLp (shape x).outside.Y⟫ =
        B x (D (dipoleJet incl z))) →
    (∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x (D (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))))
    → ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ (let w := (((x₁,x₂),s),z)
            (∀ r, ‖t.field r (b w)‖^2 - ‖t.field r (a w)‖^2 = 2*(μ*(p-q)/l^2)) ∧
            (∀ r, ‖u.field r (e w)‖^2 - ‖u.field r (d w)‖^2 = 2*(μ*(q-0)/l^2))) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
          BoundedWinding μ (totalCurrent m ρ amps) ∧
          let C := ⋃ i, (m i).tube ρ
          let J := totalCurrent m ρ amps
          let w := (((x₁,x₂),s),z)
          IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
          (z : Jet K n) = jet K n (volumeField μ J) ∧
          ∃ v : TraceVacuum l (z : Jet K n)
            (fun r => t.field r (a w)) (fun r => t.field r (b w))
            (fun r => u.field r (d w)) (fun r => u.field r (e w)),
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) := by
  intro F L P D est lon test link
  have hf : ContDiffAt ℝ 1 F (0,h) :=
    (t.smooth _ ca cb).prodMk (u.smooth _ cd ce)
  let r := fun y : Y₁ × Y₂ => fun z => t.row z y.1
  let s₂ := fun y : Y₂ => fun z => u.row z y
  have rows (x) : r (L x) = shapeRow i (val₁ x.1) (shape x).innerSide.Y (shape x).shell.Y ∧
      s₂ (L x).2 = shapeRow o (val₂ x.2) (shape x).shell.Y (shape x).outside.Y := by
    constructor
    · funext z
      exact (TraceProduct.direction F h hf x ((t.row z).comp (ContinuousLinearMap.fst ℝ Y₁ Y₂))).unique
        (t.row_variation i a b (μ*(p-q)/l^2) (motion₁ x) z)
    · funext z
      exact (TraceProduct.direction F h hf x ((u.row z).comp (ContinuousLinearMap.snd ℝ Y₁ Y₂))).unique
        (u.row_variation o d e (μ*(q-0)/l^2) (motion₂ x) z)
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have co := ck.of_isClosed_subset isClosed_closure (closure_minimal cover ck.isClosed)
  have ci := co.of_isClosed_subset isClosed_closure (nest.trans subset_closure)
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  have symm := weighted_symm oi oo axis ci co nest (fun x y => B x y) L
    (fun x => val₁ x.1) (fun x => val₂ x.2) r (fun y => s₂ y.2)
    (fun x => (reg₁ x.1).1.continuous) (fun x => (reg₂ x.2).1.continuous) l area
    (fun x => ⟨shape x,(rows x).1,(rows x).2⟩)
  obtain ⟨fred,idx⟩ := est.fredholm symm inj sep
  exact i.trace_equilibrium incl cl hp pl t u a b d e ca cb cd ce hh
    s out cp radius thin sc vac inc o mark irr oi oo nest ran op sub B sep inj
    val₁ val₂ faithful₁ faithful₂ reg₁ reg₂ atZero pos reg jump₁ jump₂ ref₁ ref₂
    area shape shellReg motion₁ motion₂ outPos cover realize nw fred idx lon test link

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
