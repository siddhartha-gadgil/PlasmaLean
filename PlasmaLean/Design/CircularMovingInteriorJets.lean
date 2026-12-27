/-
Copyright (c) 2026 PlasmaLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PlasmaLean contributors
-/
module

public import PlasmaLean.Theory.Fields.QSContinuation
public import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv

/-! # Convergence of vacuum jets inside moving domains -/

@[expose] public section
noncomputable section

namespace PlasmaLean.Circular.Construction.Flow.Persist
open Filter Set Metric Vacuum

/-- Local uniform field convergence controls every spatial jet on compact subsets
of the limiting domain. The moving domains need only contain each compact subset
eventually. There is no assertion of convergence at the moving boundary. -/
theorem vacuum_jets_on_compacts {ι : Type*} {l : Filter ι}
    {U : Set Euclid3} {D : ι → Set Euclid3}
    {B : Euclid3 → Euclid3} {F : ι → Euclid3 → Euclid3}
    (base : VacuumField U B) (vac : ∀ᶠ i in l, VacuumField (D i) (F i))
    (stay : ∀ K : Set Euclid3, K ⊆ U → IsCompact K → ∀ᶠ i in l, K ⊆ D i)
    (lim : TendstoLocallyUniformlyOn F B l U) (k : ℕ)
    {K : Set Euclid3} (sub : K ⊆ U) (cp : IsCompact K) :
    TendstoUniformlyOn (fun i => iteratedFDeriv ℝ k (F i)) (iteratedFDeriv ℝ k B) l K := by
  obtain ⟨r,hr,inc⟩ := cp.exists_cthickening_subset_open base.isOpen sub
  have inside : thickening r K ⊆ U := (thickening_subset_cthickening _ _).trans inc
  have h : ∀ᶠ i in l, InnerProductSpace.HarmonicOnNhd (F i) (thickening r K) := by
    filter_upwards [vac,stay _ inc cp.cthickening] with i v s
    exact fun x hx => v.harmonicOnNhd x (s (thickening_subset_cthickening _ _ hx))
  have jets := (lim.mono inside).iteratedFDeriv_of_harmonicOnNhd h
    (fun x hx => base.harmonicOnNhd x (inside hx)) isOpen_thickening k
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_thickening).mp jets
    K (self_subset_thickening hr K) cp

end PlasmaLean.Circular.Construction.Flow.Persist
