/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularMovingReturn
public import PlasmaLean.Design.CircularWallCurvedStack

/-! # Curved faces for cancelling returns -/

@[expose] public section
noncomputable section
namespace PlasmaLean.Circular.Construction.Flow
open Set Filter Topology Fields MeasureTheory Real
open scoped Interval
open PolynomialField Vacuum Design.RationalStellarator Real Rotation
open Harmonic Axis Control Forms Contract CircleEquation
open PlasmaLean.Circular.CoilControl.Newton

open PhaseData Stress Metric Persist

open CoilControl


theorem Persist.AngledStack.curve {R z S w : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ P Q H x b ν β : ℝ}
    (s : AngledStack R z S w V F G L μ P Q H x b)
    (ix : Irrational x) (seed : MarkedSeed (torusMap S w) (G ∘ torusMap S w) ν β) :
    CurvedStack R z S w V F G L μ P Q H x b := by
  obtain ⟨δ,W,pd,d,vf,vg,vw,per,⟨u,k,pk,e,a,h⟩,bd,eq⟩ := s
  have ag : AnalyticOnNhd ℝ (G ∘ torusMap S w) univ := by
    rw [← seed.gradient]
    exact gradient_analytic seed.ak seed.af seed.imm
  have fo := winding_frame seed.ak seed.imm ag seed.vel a h bd
  obtain ⟨g,hg⟩ := straight_face d.outer seed.ak ag a pk ix h fo
  apply StraightStack.curve
  exact ⟨δ,W,pd,d,vf,vg,vw,per,⟨u,k,pk,e,a,h⟩,bd,fo,⟨g,k,pk,hg⟩,eq⟩

def CurvedReturn (R z : ℝ → ℝ → ℝ) (V : Set Space) (F G : Space → Space)
    (L μ P Q H a b β : ℝ) :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ x y : ℝ, |x-a| < h ∧ |y-b| < h ∧ x ≠ a ∧
    Irrational x ∧ Irrational y ∧
    (∃ γ : ℝ, 0 < γ ∧ x ∈ retained γ 3 ∧ y ∈ retained γ 3) ∧ ∃ A c : ℝ → ℝ → ℝ,
    EmbeddedTorus A c ∧ AnalyticOnNhd ℝ (torusMap A c) univ ∧
    closure (core R z) ⊆ core A c ∧
    Disjoint (range (torusMap A c)) (closure (core R z)) ∧
    (∀ l : ℝ, 0 < l → FieldTorus (l • G) A c x) ∧
    Nonempty (MarkedSeed (torusMap A c) (G ∘ torusMap A c) x β) ∧
    (∀ φ, meridional (torusMap A c) (L • G) φ = L*(2*π*β)) ∧
    CurvedStack R z A c V F G L μ P Q H y 0


theorem CancellingReturn.curve {R z : ℝ → ℝ → ℝ} {V : Set Space}
    {F G : Space → Space} {L μ P Q H a b β : ℝ}
    (h : CancellingReturn R z V F G L μ P Q H a b β) :
    CurvedReturn R z V F G L μ P Q H a b β := by
  filter_upwards [h] with t ht
  obtain ⟨x,y,da,db,ne,ix,iy,hγ,A,c,em,ak,nest,dis,tor,⟨seed⟩,per,s⟩ := ht
  exact ⟨x,y,da,db,ne,ix,iy,hγ,A,c,em,ak,nest,dis,tor,⟨seed⟩,per,s.curve iy seed⟩

theorem Persist.inner_curved {p : Poly} {S w : ℝ → ℝ → ℝ} {W : Space → Space} {t x r β κ : ℝ}
    (o : IrrationalTorus p S w κ) (ak : AnalyticOnNhd ℝ (torusMap S w) univ)
    (tr : WindingTrace (torusMap S w) (target p ∘ torusMap S w) t x r β)
    (pr : 0 < r) (ix : Irrational x) (val : ∀ z, W (torusMap S w z) = tr.X z)
    (gap : ∃ c : ℝ, 0 < c ∧ ∀ z, ∀ l : ℝ, c ≤ ‖W (torusMap S w z) - l • target p (torusMap S w z)‖) :
    WallFrame (torusMap S w) (target p ∘ torusMap S w) (W ∘ torusMap S w) ∧
    ∃ i : CurvedFace, i.X = target p ∧ i.Y = W ∧ i.ω = x ∧ i.lower = r ∧
      range i.toTestFace.map = range (torusMap S w) ∧
      i.toTestFace.Realizes (torusMap S w) (target p) W x r := by
  have sub : range (torusMap S w) ⊆ domain := fun _ hv => o.in_domain hv
  have fi := inner_frame o ak sub tr val gap
  have ax : AnalyticOnNhd ℝ (target p ∘ torusMap S w) univ :=
    fun q hq => (target_analytic p (sub (mem_range_self q))).comp (ak q hq)
  obtain ⟨f,hf⟩ := straight_face o.2.2.2.2.1 ak ax tr pr ix val fi
  obtain ⟨i,rfl,hx,hy,hω,hl,ran⟩ := hf.curve pr
  exact ⟨fi,i,hx,hy,hω,hl,ran,hf⟩

end PlasmaLean.Circular.Construction.Flow
