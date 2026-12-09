-- evolve: parents = gen-000/large_oblique, gen-000/oblique
-- evolve: strategy = combine two oblique shells
def candidate : List FlowMode := [⟨3, 4, 1⟩, ⟨4, 3, 1⟩, ⟨1, 2, 1⟩, ⟨2, 1, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 280 := by rfl
theorem score_value : modeScore candidate = 1 := by rfl
