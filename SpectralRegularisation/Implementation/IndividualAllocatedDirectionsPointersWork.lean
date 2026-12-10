module

public import SpectralRegularisation.Implementation.IndividualAllocatedDirectionsHeaderWork

@[expose] public section

/-! Exact physical pointers obtained from the fixed ordinary SSA header. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualAllocatedDirectionsState
open DeterministicSpectralRegularisation NLANaturalIndexCode
  NLAIndividualAllocatedDirectionsProgram NLAIndividualPhysicalSigns

theorem selector_base_formula (n : ℕ) : scaledOutputBase n n=4*(n*n)+12*n+3 := by
  unfold scaledOutputBase twoPassRightBase outerSignBase outerCoefficientBase
  ring

theorem header_matrix_pointers (s : MachineState) :
    (headerState s).indices 110026=s.indices 31+virtualLeft (s.indices 0) ∧
      (headerState s).indices 110027=s.indices 31+virtualRight (s.indices 0) ∧
      (headerState s).indices 110028=s.indices 31+virtualWeights (s.indices 0) ∧
      (headerState s).indices 110025=s.indices 31+arenaLength (s.indices 0) := by
  let f:=(headerState s).indices
  have E (a : Assignment) (ha : a∈headerAssignments) : f (destination a)=value a f :=
    header_equations s a ha
  have hb : f 110900=s.indices 31 := (header_dimensions s).2.1
  have hL : f 110020=virtualLeft (s.indices 0) := (header_virtual s).1
  have hR : f 110021=virtualRight (s.indices 0) := (header_virtual s).2.1
  have hW : f 110022=virtualWeights (s.indices 0) := (header_virtual s).2.2.1
  have hA : f 110023=arenaLength (s.indices 0) := (header_virtual s).2.2.2
  have hz : f 110910=0 := (header_constants s).1
  have hEnd : f 110024=s.indices 31+arenaLength (s.indices 0) := by
    simpa only [destination,value,hb,hA] using E (.add 110024 110900 110023)
      (by decide +kernel)
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [destination,value,hb,hL] using E (.add 110026 110900 110020)
      (by decide +kernel)
  · simpa only [destination,value,hb,hR] using E (.add 110027 110900 110021)
      (by decide +kernel)
  · simpa only [destination,value,hb,hW] using E (.add 110028 110900 110022)
      (by decide +kernel)
  · simpa only [destination,value,hEnd,hz,Nat.add_zero] using E (.add 110025 110024 110910)
      (by decide +kernel)

theorem header_vector_pointers (s : MachineState) :
    (headerState s).indices 110010=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0) ∧
      (headerState s).indices 110011=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+2*s.indices 0 ∧
      (headerState s).indices 110012=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+4*s.indices 0 ∧
      (headerState s).indices 110013=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+6*s.indices 0 ∧
      (headerState s).indices 110014=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+8*s.indices 0 ∧
      (headerState s).indices 110015=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+10*s.indices 0 ∧
      (headerState s).indices 110016=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+12*s.indices 0 := by
  let f:=(headerState s).indices
  have E (a : Assignment) (ha : a∈headerAssignments) : f (destination a)=value a f :=
    header_equations s a ha
  have hYT : f 110025=s.indices 31+arenaLength (s.indices 0) := (header_matrix_pointers s).2.2.2
  have hWords : f 110006=2*(s.indices 0*s.indices 0) := (header_dimensions s).2.2.2.1
  have hVector : f 110007=2*s.indices 0 := (header_dimensions s).2.2.2.2
  have hU : f 110010=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,hYT,hWords] using E (.add 110010 110025 110006)
      (by decide +kernel)
  have hV : f 110011=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+2*s.indices 0 := by
    simpa only [destination,value,hU,hVector] using E (.add 110011 110010 110007)
      (by decide +kernel)
  have hA : f 110012=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+4*s.indices 0 := by
    have he:=E (.add 110012 110011 110007) (by decide +kernel)
    simp only [destination,value,hV,hVector] at he
    omega
  have hB : f 110013=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+6*s.indices 0 := by
    have he:=E (.add 110013 110012 110007) (by decide +kernel)
    simp only [destination,value,hA,hVector] at he
    omega
  have hAU : f 110014=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+8*s.indices 0 := by
    have he:=E (.add 110014 110013 110007) (by decide +kernel)
    simp only [destination,value,hB,hVector] at he
    omega
  have hRV : f 110015=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+10*s.indices 0 := by
    have he:=E (.add 110015 110014 110007) (by decide +kernel)
    simp only [destination,value,hAU,hVector] at he
    omega
  have hF : f 110016=s.indices 31+arenaLength (s.indices 0)+2*(s.indices 0*s.indices 0)+12*s.indices 0 := by
    have he:=E (.add 110016 110015 110007) (by decide +kernel)
    simp only [destination,value,hRV,hVector] at he
    omega
  exact ⟨hU,hV,hA,hB,hAU,hRV,hF⟩

theorem header_real_output_pointers (s : MachineState) :
    (headerState s).indices 110030=s.indices 31+scaledOutputBase (s.indices 0) (s.indices 0) ∧
      (headerState s).indices 110031=s.indices 31+scaledOutputBase (s.indices 0) (s.indices 0)+s.indices 0 := by
  let f:=(headerState s).indices
  have E (a : Assignment) (ha : a∈headerAssignments) : f (destination a)=value a f :=
    header_equations s a ha
  have hn : f 110000=s.indices 0 := (header_dimensions s).1
  have hb : f 110900=s.indices 31 := (header_dimensions s).2.1
  have hs : f 110005=s.indices 0*s.indices 0 := (header_dimensions s).2.2.1
  have h4 : f 110032=4 := E (.literal 110032 4) (by decide +kernel)
  have h12 : f 110033=12 := E (.literal 110033 12) (by decide +kernel)
  have h3 : f 110034=3 := E (.literal 110034 3) (by decide +kernel)
  have hA : f 110035=4*(s.indices 0*s.indices 0) := by
    simpa only [destination,value,h4,hs] using E (.mul 110035 110032 110005)
      (by decide +kernel)
  have hB : f 110036=12*s.indices 0 := by
    simpa only [destination,value,h12,hn] using E (.mul 110036 110033 110000)
      (by decide +kernel)
  have hC : f 110037=4*(s.indices 0*s.indices 0)+12*s.indices 0 := by
    simpa only [destination,value,hA,hB] using E (.add 110037 110035 110036)
      (by decide +kernel)
  have hD : f 110038=scaledOutputBase (s.indices 0) (s.indices 0) := by
    simpa only [destination,value,hC,h3,selector_base_formula] using E (.add 110038 110037 110034)
      (by decide +kernel)
  have hU : f 110030=s.indices 31+scaledOutputBase (s.indices 0) (s.indices 0) := by
    simpa only [destination,value,hb,hD] using E (.add 110030 110900 110038)
      (by decide +kernel)
  refine ⟨hU,?_⟩
  simpa only [destination,value,hU,hn] using E (.add 110031 110030 110000)
    (by decide +kernel)

end NLAIndividualAllocatedDirectionsState
end
