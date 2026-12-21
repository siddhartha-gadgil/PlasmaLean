/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Design.CircularShellTwoFaces
public import PlasmaLean.Design.CircularShellFlux

/-! # Exact tangency and weak magnetic balance at distinct interfaces -/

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

open PhaseData Stress
variable {p : Poly} {F : Flow p (2*π)} {R z : ℝ → ℝ → ℝ} {ι : ℝ}
  {V : Set Space} {B : Space → Space} {σ c ω : ℝ} {S : Set Plane}
  {Y : ℝ → Plane} (d : SectionWitness F R z ι)

def SolenoidalFamily (W : Space → Space) (μ P Q H : ℝ) (V : Set Space) (B : Space → Space) (L Ω b : ℝ) :=
  ∀ ξ : ℝ, 0 < ξ → ∃ γ : ℝ, 0 < γ ∧ ∃ᶠ ω in 𝓝 Ω, ω ≠ Ω ∧ ω/(2*π) ∈ CoilControl.retained γ 6 ∧
    ∃ Z : ℝ → Plane, ShellControl d V B Z ω ∧ SweptTorus V B Z ω d.k ∧
      Disjoint (sweepRange B Z ω d.k) (closure (core R z)) ∧
      TwoFaces R z (sweepR B Z ω d.k) (sweepZ B Z ω d.k) V (L • target p)
        (L • B) (L • W) μ P Q H ξ ∧
      let K := sweptMap B Z ω d.k
      (∀ φ, meridional K (L • B) φ = L*(2*π*b)) ∧
      Nonempty (MarkedSeed K (B ∘ K) (d.k-ω/(2*π)) b)

theorem solenoidal_family {U : Set Space} {W : Space → Space} {L Ω b μ P Q H : ℝ}
    (o : IrrationalTorus p R z ι) (vf : VacuumField domain (L • target p))
    (pm : 0 < μ) (zw : ZeroPeriod (torusMap R z) (L • W))
    (tgi : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = (L • B) (torusMap R z q))
    (ji : ∀ q, ‖(L • B) (torusMap R z q)‖^2 =
      ‖(L • target p) (torusMap R z q)‖^2 + 2*μ*(P-Q))
    (vb : VacuumField V B) (vw : VacuumField U W)
    (su : range (torusMap R z) ⊆ U)
    (tan : ∀ q, ∃ v, fderiv ℝ (torusMap R z) q v = W (torusMap R z q))
    (jump : ∀ x ∈ range (torusMap R z), ‖L • W x‖^2 = ‖L • B x‖^2 + 2*μ*(Q-H))
    (fam : MarkedFamily d V B L Ω b) : SolenoidalFamily d W μ P Q H V B L Ω b := by
  have i := o.2.2.2.2.1
  obtain ⟨C,sw,eq,get⟩ := fam
  intro ε pe
  have j : EmbeddedTorus (sweepR B C Ω d.k) (sweepZ B C Ω d.k) := sw.2.2.2.2.1
  have e : range (torusMap (sweepR B C Ω d.k) (sweepZ B C Ω d.k)) =
      range (torusMap R z) := eq
  obtain ⟨δ,pd,go⟩ := defect_move j vb vw sw.2.2.2.2.2.2 (e.subset.trans su)
    (transfer_tangent i j e.symm tan) (fun x hx => jump x (e.subset hx)) (lt_min (half_pos pe) one_pos)
  obtain ⟨a,pa,zero⟩ := flux_move i j e.symm o.in_domain (vw.smul L) su (zw 0)
  obtain ⟨γ,pg,fr⟩ := get (min a δ) (lt_min pa pd)
  refine ⟨γ,pg,fr.mono ?_⟩
  rintro ω ⟨ne,freq,Z,sh,tor,out,m,mer,seed⟩
  have emb : EmbeddedTorus (sweepR B Z ω d.k) (sweepZ B Z ω d.k) := tor.2.2.2.2.1
  have z0 := zero emb (fun q => ⟨(m q).1.trans (min_le_left _ _),(m q).2.trans (min_le_left _ _)⟩)
  have fix := corrected_collar emb tor.2.2.2.2.2.1 vw z0 pe (go
    (fun q => ⟨(m q).1.trans (min_le_right _ _),(m q).2.trans (min_le_right _ _)⟩))
  refine ⟨ne,freq,Z,sh,tor,out,two_faces sh.2 vf (vb.smul L) (field_tangent o L)
    tgi ?_ pm ji fix,mer,seed⟩
  intro q
  obtain ⟨h⟩ := seed
  obtain ⟨l,pl,el⟩ := h.vel q
  refine ⟨(L/l) • ((d.k:ℝ)-ω/(2*π),1),?_⟩
  change fderiv ℝ (sweptMap B Z ω d.k) q _ = _
  rw [map_smul,el,smul_smul,div_mul_cancel₀ _ pl.ne']
  rfl

end Persist

end PlasmaLean.Circular.Construction.Flow
