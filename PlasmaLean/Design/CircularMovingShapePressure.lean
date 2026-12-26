/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingAdjointTest

/-! # Coil pressure correction from shape fields and an adjoint response -/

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

theorem shape_pressure
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    (hp : 0 < μ)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    {H : Space → Space} (hh : (h : Jet K n) = jet K n H)
    (s : CurvedFace) (out : s.Outward (core s.R s.z))
    (cp : IsCompact (closure (core s.R s.z)))
    {Ω : Set Space} (radius : ∀ a u, 0 < s.R a u)
    (thin : ∀ x ∈ closure (core s.R s.z), Metric.infDist x mirrorAxis < 1)
    (sc : closure (core s.R s.z) ⊆ Ω) (vac : VacuumField Ω H)
    (inc : K ⊆ core s.R s.z)
    (o : CurvedFace) {O : Set Space} {T G : Map3}
    {ξ β : ℝ} (mark : MarkedSeed T G ξ β) (irr : Irrational ξ)
    (oi : i.Outward (core i.R i.z)) (oo : o.Outward (core o.R o.z))
    (nest : closure (core i.R i.z) ⊆ core o.R o.z)
    (ran : range o.toTestFace.map = range T)
    (op : IsOpen O) (sub : closure (i.annulus o) ⊆ O)
    (B : (X₁ × X₂) →ₗ[ℝ] (Y₁ × Y₂) →ₗ[ℝ] ℝ)
    (sep : ∀ y, (∀ x, B x y = 0) → y = 0) (inj : Function.Injective B)
    (index_zero : Module.finrank ℝ L.ker = Module.finrank ℝ ((Y₁ × Y₂) ⧸ L.range))
    (val₁ : X₁ → Label) (val₂ : X₂ → Label)
    (faithful₁ : ∀ x, val₁ x = 0 → x = 0) (faithful₂ : ∀ x, val₂ x = 0 → x = 0)
    (reg₁ : ∀ x, ContDiff ℝ 2 (val₁ x) ∧
      (∀ s t, val₁ x (s+2*π,t) = val₁ x (s,t)) ∧ ∀ s t, val₁ x (s,t+2*π) = val₁ x (s,t))
    (reg₂ : ∀ x, ContDiff ℝ 2 (val₂ x) ∧
      (∀ s t, val₂ x (s+2*π,t) = val₂ x (s,t)) ∧ ∀ s t, val₂ x (s,t+2*π) = val₂ x (s,t))
    (row : Y₂ → Label) (zero : row 0 = 0)
    (pos : ∀ a u, 0 < i.R a u) {f : Space → ℝ}
    (reg : ∀ q, ContDiffAt ℝ 1 f (i.toTestFace.map q))
    (lon : ∀ x, i.pressureResponse (val₁ x) (longitudeField + gradient f) = B (x,0) (P 1))
    (middle : ∀ x, ∃ (D : Space → Space) (φ : Space → ℝ),
      VacuumField (i.annulus o) D ∧ ContDiffOn ℝ 2 D O ∧ (∀ q, DifferentiableAt ℝ φ (T q)) ∧
      (∀ q, D (T q) = gradient φ (T q)) ∧ (∀ q, ⟪D (o.toTestFace.map q),o.N q⟫ = 0) ∧
      (∀ q, ⟪D (T q),G q⟫ = row (L (x,0)).2 q) ∧
      ∀ q, fderiv ℝ (i.fluxWeight*val₁ x) q (i.ω,1) =
        i.area q * ⟪D (i.toTestFace.map q),i.N q⟫)
    (firstRow : Y₁ × Y₂ → Label) (secondRow : Y₂ → Label) (scale : ℝ)
    (area : ∀ x y, B x y = scale * (weightedRow i (val₁ x.1) (firstRow y) +
      weightedRow o (val₂ x.2) (secondRow y.2)))
    (shape : ∀ x : X₁ × X₂, ShapeDerivative i o (val₁ x.1) (val₂ x.2))
    (rows : ∀ x, firstRow (L x) =
        shapeRow i (val₁ x.1) (shape x).innerSide.Y (shape x).shell.Y ∧
      secondRow (L x).2 = shapeRow o (val₂ x.2) (shape x).shell.Y (shape x).outside.Y)
    (test : ∀ (z : Frame K) x, L x = 0 →
      μ/4 * Newtonian.mass * ⟪(shape x).outside.Y z.centre,cross z.u z.v⟫ =
        B x (D (dipoleJet incl z)))
    (link : ∀ x, L x = 0 → ∃ φ : Space → ℝ, (∀ q, ContDiffAt ℝ 1 φ (o.toTestFace.map q)) ∧
      o.pressureResponse (val₂ x.2) (linkField μ 1 + gradient φ) = B x (D (unitJet incl (link_ok (fun x hx => thin x (subset_closure (inc hx)))))))
    (outPos : ∀ a u, 0 < o.R a u) (cover : core o.R o.z ⊆ K)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  let _ : CompactSpace ↥angularCell :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨f,a,cc,cu,cv,ca,eq⟩ := s.incident_layer out cp radius thin sc vac inc hp
  have os : IsOpen (core s.R s.z) :=
    s.emb.periodicTorus.isCompact_range_torusMap.isClosed.isOpen_compl.pathComponentIn _
  have small : ∀ x ∈ K, Metric.infDist x mirrorAxis < 1 :=
    fun x hx => thin x (subset_closure (inc hx))
  let frame := f
  let Z := Fin 3 × ↥angularCell
  let ν : Measure Z := Measure.count.prod squareMeasure
  let b₀ := toroidalPeriod H s.R s.z 0 / axisPeriod (linkField μ 1)
  have ck : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  have cov := closure_minimal cover ck.isClosed
  have co := ck.of_isClosed_subset isClosed_closure cov
  have ci := co.of_isClosed_subset isClosed_closure (nest.trans subset_closure)
  have ne : (core i.R i.z).Nonempty := by
    obtain ⟨d,pd,go⟩ := oi
    exact ⟨_,(go _ ⟨half_pos pd,half_lt_self pd⟩ 0).1⟩
  have axis : circle 0 ∈ core i.R i.z :=
    mem_pathComponentIn_self (pathComponentIn_nonempty_iff.mp ne)
  have symm := weighted_symm oi oo axis ci co nest (fun x y => B x y) L
    (fun x => val₁ x.1) (fun x => val₂ x.2) firstRow (fun y => secondRow y.2)
    (fun x => (reg₁ x.1).1.continuous) (fun x => (reg₂ x.2).1.continuous) scale area
    (fun x => ⟨shape x,(rows x).1,(rows x).2⟩)
  let _ : MeasurableSpace (Frame K) := ⊤
  let g : Z ⊕ Frame K → Frame K := Sum.elim frame id
  let w : Z ⊕ Frame K → ℝ := Sum.elim a (fun _ => 0)
  have emb : MeasurableEmbedding (Sum.inl : Z → Z ⊕ Frame K) :=
    ⟨Sum.inl_injective,measurable_inl,fun _ hs => hs.inl_image⟩
  have layer : h = b₀ • unitJet incl (link_ok small) +
      ∫ z, w z • dipoleJet incl (g z) ∂ν.map Sum.inl := by
    rw [emb.integral_map]
    exact filament_layer incl cl (link_ok small) frame cc cu cv ca hh os inc eq
  have inc : range o.toTestFace.map ⊆ K := by
    rw [o.closure_core_eq oo] at cov
    exact subset_union_right.trans cov
  let p := fun i => dipoleJet incl (g i)
  let R := D.comp (traceSpan p).subtypeL
  have realize (x) (hx : L x = 0) :
      ∃ (Y : Space → Space) (t : traceSpan p),
        (∀ q, torusForm Y o.R o.z q =
          fderiv ℝ (fun z => fderiv ℝ (o.fluxWeight*val₂ x.2) z (o.ω,1)) q) ∧
        o.pressureResponse (val₂ x.2) Y = B x (R t) := by
    obtain ⟨cg,ga,gu⟩ := reg₂ x.2
    exact o.adjoint_test oo cover small hp cg ga gu (shape x).outside
      (shape x).outerTrace.outer_flux ((B x).comp R.toLinearMap)
      (fun z => ⟨traceGen p (Sum.inr z),test z x hx⟩)
  obtain ⟨U,_,⟨data⟩⟩ := i.annular_stack (μ := μ) (R := R)
    o mark irr oi oo nest ran op sub B symm sep inj index_zero val₁ val₂ faithful₁ faithful₂ reg₁
    (fun x _ => reg₂ x.2) row zero pos reg lon middle
    realize link
  have total : ∀ q : traceSpan p →L[ℝ] ℝ, q 0 = 0 → (∀ z, q (traceGen p z) = 0) →
      ∃ t : traceSpan p, 0 ≤ q t ∧ (q t = 0 → q = 0) ∧ q + (0 : traceSpan p →L[ℝ] ℝ) = 0 := by
    intro q _ ann
    have e := traceGen_total p q ann
    exact ⟨0,by simp,fun _ => e,by simp [e]⟩
  exact stack_pressure (p := traceGen p) (Λ := fun _ => 0) incl cl o.periodic_c2
    (o.thin_of_cover outPos inc small) small hp g hf base df fred layer (fun _ => le_rfl)
    total (map_zero _) (fun _ => rfl) o.irr data nw

end Persist.CurvedFace
end PlasmaLean.Circular.Construction.Flow
