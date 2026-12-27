/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingEntryDecay

/-! # Equilibrium from bounds along the two angular actions -/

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

open Frequency SmoothBoundary

open TraceProduct

/-- Control of one derivative order in each angular direction suffices. -/
theorem orbit_equilibrium {r : ℕ} (hr : 5 ≤ r)
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {h : V} (hp : 0 < μ) {l p q : ℝ} (pl : 0 < l)
    (a b : ((SurfacePair) × ℝ) × V → VectorModes) (d e : ((SurfacePair) × ℝ) × V → VectorModes)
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
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (jump₁ : i.BaseJump l μ p q) (jump₂ : o.BaseJump l μ q 0)
    (ref₁ : (spectralTrace (Nat.le_of_succ_le hr)).Reference i a b (0,h)) (ref₂ : (spectralTrace (Nat.le_of_succ_le hr)).Reference o d e (0,h))
    (shape : ∀ x : SurfacePair, ShapeDerivative i o (synthesis (r+1) x.1) (synthesis (r+1) x.2))
    (shellReg : ∀ x, ContDiffOn ℝ 2 (shape (x,0)).shell.Y O)
    (motion₁ : ∀ x, (spectralTrace (Nat.le_of_succ_le hr)).PressurePath i a b (shapePath h x) (synthesis (r+1) x.1)
      (shape x).innerSide.Y (shape x).shell.Y)
    (motion₂ : ∀ x, (spectralTrace (Nat.le_of_succ_le hr)).PressurePath o d e (shapePath h x) (synthesis (r+1) x.2)
      (shape x).shell.Y (shape x).outside.Y)
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    (realize : ∀ᶠ w : ((SurfacePair) × ℝ) × V in 𝓝 (0,h),
      ∀ (U : Set Space) (Y : Space → Space), K ⊆ U → VacuumField U Y →
      (w.2 : Jet K n) = jet K n Y →
      Nonempty (TraceVacuum l (w.2 : Jet K n)
        (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (a w)) (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (b w))
        (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (d w)) (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (e w))))
    {M : ℝ}
    (dx : ∀ b c, OrbitBound (entry shape b c) Prod.fst (r+6) M)
    (dy : ∀ b c, OrbitBound (entry shape b c) Prod.snd (r+6) M)
    {W : Set (((SurfacePair) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    i.ProjectedChange (spectralTrace (Nat.le_of_succ_le hr)) a b (periodPath (SurfacePair) h) (l⁻¹ • (longitudeField + gradient f)) →
    let change := fun (w : V) (A : Space → Space) =>
      i.FieldChange (spectralTrace (Nat.le_of_succ_le hr)) a b (incidentPath (SurfacePair) h w) 0 ∧
      o.FieldChange (spectralTrace (Nat.le_of_succ_le hr)) d e (incidentPath (SurfacePair) h w) (l⁻¹ • A)
    (∀ z : Frame K, ∃ g : HarmonicSide (core o.R o.z)ᶜ,
      MemLp g.Y 2 (volume.restrict (core o.R o.z)ᶜ) ∧
      change (dipoleJet incl z) (dipole μ z.centre z.u z.v + g.Y) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r,
        ⟪(spectralTrace (Nat.le_of_succ_le hr)).field r (e (incidentPath (SurfacePair) h (dipoleJet incl z) s)),o.N r⟫ = 0) →
    (∃ φ : Space → ℝ, (∀ r, ContDiffAt ℝ 1 φ (o.toTestFace.map r)) ∧
      change (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))
        (linkField μ 1 + gradient φ))
    → ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (amps : Fin N → ℝ) (x₁ : ScalarModes) (x₂ : ScalarModes) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ (let w := (((x₁,x₂),s),z)
            (∀ r, ‖(spectralTrace (Nat.le_of_succ_le hr)).field r (b w)‖^2 - ‖(spectralTrace (Nat.le_of_succ_le hr)).field r (a w)‖^2 = 2*(μ*(p-q)/l^2)) ∧
            (∀ r, ‖(spectralTrace (Nat.le_of_succ_le hr)).field r (e w)‖^2 - ‖(spectralTrace (Nat.le_of_succ_le hr)).field r (d w)‖^2 = 2*(μ*(q-0)/l^2))) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (amps i) p) = amps i) ∧
          BoundedWinding μ (totalCurrent m ρ amps) ∧
          let C := ⋃ i, (m i).tube ρ
          let J := totalCurrent m ρ amps
          let w := (((x₁,x₂),s),z)
          IsCompact C ∧ K ⊆ Cᶜ ∧ (∀ x ∉ C, J x = 0) ∧ VacuumField Cᶜ (volumeField μ J) ∧
          (z : Jet K n) = jet K n (volumeField μ J) ∧
          ∃ v : TraceVacuum l (z : Jet K n)
            (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (a w)) (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (b w))
            (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (d w)) (fun r => (spectralTrace (Nat.le_of_succ_le hr)).field r (e w)),
            Stress.Equilibrium Cᶜ μ (v.pressure p q) (v.field (volumeField μ J)) := by
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have co := ck.of_isClosed_subset isClosed_closure (closure_minimal cover ck.isClosed)
  have ci := co.of_isClosed_subset isClosed_closure (nest.trans subset_closure)
  have axis : circle 0 ∈ core i.R i.z := by
    obtain ⟨δ,pδ,go⟩ := oi
    exact mem_pathComponentIn_self
      (pathComponentIn_nonempty_iff.mp ⟨_,(go _ ⟨half_pos pδ,half_lt_self pδ⟩ 0).1⟩)
  obtain ⟨C,pC,bd⟩ := entry_decay i o oi oo axis ci co nest (by omega : 4 ≤ r+1) shape
    (r+1+4) dx dy
  refine i.cartesian_equilibrium hr incl cl hp pl a b d e ca cb cd ce hh
    s out cp radius thin sc vac inc o mark irr oi oo nest ran op sub
    pos reg jump₁ jump₂ ref₁ ref₂ shape shellReg motion₁ motion₂ outPos cover realize
    (C := l*C) (by positivity) ?_ nw
  intro m j k
  rw [pairBuild_single,pairBuild_single,abs_mul,abs_of_pos pl,mul_assoc,mul_assoc]
  simp only [tag,fold_zero]
  exact mul_le_mul_of_nonneg_left (bd j.1 k.1 j.2.val k.2.val) pl.le

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
