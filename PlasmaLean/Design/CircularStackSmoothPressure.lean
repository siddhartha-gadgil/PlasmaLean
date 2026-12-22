/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularStackSmooth

/-! # Pressure correction using only the smooth shape obstructions -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.CoilControl
open Set Filter Topology Fields MeasureTheory Real
open Forms Construction.Flow

variable {K : Set Space} [CompactSpace ↥K] {n : ℕ} {μ : ℝ}
  {V : Submodule ℝ (Jet K n)}

variable {T X₁ X₂ Y₁ Y₂ : Type*}
  [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂]
  [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]

variable [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂]


omit [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace Y₁] [CompleteSpace Y₂] in
theorem StackData.kernel_pairing {Z : Type*} {Ω U : Set Space}
    {S₁ S₂ : AnglePoint → Space} {σ ν₀ μ ω : ℝ} {r z : ℝ → ℝ → ℝ}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂}
    {R : T →L[ℝ] Y₁ × Y₂} {m : Y₁ × Y₂}
    (fred : L.IsFredholm) (d : StackData Ω U S₁ S₂ σ ν₀ r z μ L P R m ω)
    (p : Z → T)
    (trace : ∀ g, L g = 0 → d.B g (P 1) = 0 → (∀ z, d.B g (R (p z)) = 0) →
      ∀ t, d.B g (R t) = 0) :
    SurfacePairing r z μ (L.coprod P) (R.comp (traceSpan p).subtypeL) m ω := by
  intro ℓ ann
  have shape : ∀ y ∈ L.range, ℓ y = 0 := by
    rintro _ ⟨x,rfl⟩
    exact ann _ ⟨(x,0),by simp⟩
  obtain ⟨g,rep⟩ := kernel_representation fred d.index_zero d.B d.symm d.inj ℓ shape
  obtain ⟨ker,lon⟩ := kernel_pair L P (fun x y => d.B x y) d.symm d.sep ann rep
  obtain ⟨w,ρ,b,v,t,nz,hg,pos,cw,pa,pu,cv,va,vu,test,pair⟩ := d.pairing fred ℓ ann
  obtain ⟨u,e⟩ := traceGen_match p ((d.B g).comp R.toLinearMap) t
    (fun kill => trace g ker ((rep _).symm.trans lon) kill t)
  refine ⟨w,ρ,b,v,u,nz,hg,pos,cw,pa,pu,cv,va,vu,test.trans ?_,pair⟩
  rw [rep,rep]
  exact e

/-- Only shape kernel elements invisible to the longitude control need a
trace implication. No density statement about general boundary distributions
or positivity of a Dirichlet-to-Neumann operator is required. -/
theorem stack_smooth_pressure {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    (incl : loopSpan K n μ ≤ V) (cl : IsClosed (V : Set (Jet K n)))
    {F : ((X₁ × X₂) × ℝ) × V → Y₁ × Y₂} {h : V}
    {L : X₁ × X₂ →L[ℝ] Y₁ × Y₂} {P : ℝ →L[ℝ] Y₁ × Y₂} {D : V →L[ℝ] Y₁ × Y₂}
    {Ω U : Set Space} {S₁ S₂ : AnglePoint → Space} {σ ν₀ : ℝ}
    {p : Z → T} {a : Z → ℝ} {b₀ ω : ℝ}
    {R : T →L[ℝ] Y₁ × Y₂}
    {r z : ℝ → ℝ → ℝ} (tor : PeriodicC2Torus r z) (thin : Thin r z)
    (small : ∀ x ∈ K, Metric.infDist x PhaseData.mirrorAxis < 1) (hp : 0 < μ)
    (frame : Z → Frame K)
    (hf : ContDiffAt ℝ 1 F (0,h)) (base : F (0,h) = 0)
    (df : HasFDerivAt F ((L.coprod P).coprod D) (0,h)) (fred : L.IsFredholm)
    (layer : h = b₀ • unitJet incl (link_ok small) + ∫ z, a z • dipoleJet incl (frame z) ∂ν)
    (rp : ∀ z, R (p z) = D (dipoleJet incl (frame z)))
    (irr : Irrational ω) (data : StackData Ω U S₁ S₂ σ ν₀ r z μ L P R (D (unitJet incl (link_ok small))) ω)
    (trace : ∀ g, L g = 0 → data.B g (P 1) = 0 → (∀ z, data.B g (R (p z)) = 0) →
      ∀ t, data.B g (R t) = 0)
    {W : Set (((X₁ × X₂) × ℝ) × V)} (nw : W ∈ 𝓝 (0,h)) :
    ∃ (N : ℕ) (m : Fin N → Mount), (∀ i, LoopOK K (m i).line) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, (∀ i, (m i).Clear K ρ) ∧
        Pairwise (fun i j => Disjoint ((m i).tube ρ) ((m j).tube ρ)) ∧
        ∃ (b : Fin N → ℝ) (x₁ : X₁) (x₂ : X₂) (s : ℝ) (z : V),
          (((x₁,x₂),s),z) ∈ W ∧ F (((x₁,x₂),s),z) = (0,0) ∧
          (∀ i, (∫ p in Metric.closedBall (0 : DiskPoint) ρ, (m i).density ρ (b i) p) = b i) ∧
          BoundedWinding μ (totalCurrent m ρ b) ∧
          (z : Jet K n) = jet K n (volumeField μ (totalCurrent m ρ b)) := by
  have total : ∀ q : traceSpan p →L[ℝ] ℝ, q 0 = 0 → (∀ z, q (traceGen p z) = 0) →
      ∃ t : traceSpan p, 0 ≤ q t ∧ (q t = 0 → q = 0) ∧ q + (0 : traceSpan p →L[ℝ] ℝ) = 0 := by
    intro q _ ann
    have e := traceGen_total p q ann
    exact ⟨0,by simp,fun _ => e,by simp [e]⟩
  obtain ⟨N,m,ok,ev⟩ := cartesian_pressure (p := traceGen p)
    (Λ := fun _ => 0) incl cl tor thin small hp frame hf base df
    (augment_fredholm fred P) layer (fun _ => le_rfl) total
    (map_zero _) rp irr (data.kernel_pairing fred p trace) nw
  refine ⟨N,m,ok,?_⟩
  filter_upwards [ev] with ρ hρ
  obtain ⟨clear,sep,b,⟨⟨x₁,x₂⟩,s⟩,z,hx,hz,cut,bnd,eq⟩ := hρ
  exact ⟨clear,sep,b,x₁,x₂,s,z,hx,hz,cut,bnd,eq⟩

end PlasmaLean.Circular.CoilControl
