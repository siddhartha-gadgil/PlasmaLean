-- evolve: parents = gen-001/paired_five, gen-000/axes
-- evolve: strategy = introduce a foreign fundamental
def candidate : List FlowMode := [⟨1, 2, 1⟩, ⟨2, 1, 1⟩, ⟨1, -2, 1⟩, ⟨2, -1, 1⟩, ⟨0, 1, 1⟩]
theorem feasible : modeListOK candidate = true := by rfl
theorem defect_value : coeffDefect candidate = 32 := by rfl
theorem score_value : modeScore candidate = 15 := by rfl
