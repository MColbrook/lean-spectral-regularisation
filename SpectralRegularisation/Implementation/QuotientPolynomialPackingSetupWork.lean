module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingInvariantWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingSetup
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLAQuotientPolynomialPackingProgram NLAQuotientPolynomialPackingCalls
open NLAQuotientPolynomialPackingCached NLAQuotientPolynomialPackingInvariant

theorem setup_execution (m b source output : ℕ) (initial : MachineState)
    (hp : initial.pc=address 0)
    (hm : initial.indices 66000=m) (hb : initial.indices 66001=b)
    (hs : initial.indices 66002=source) (ho : initial.indices 66003=output) :
    ∃ticks final,execute packingProgram ticks initial=some final ∧ final.pc=address 2 ∧
      RunInvariant m b source output initial 0 final ∧ ticks ≤ 32*m*b+24 := by
  let a:=prepared 0 1 setupAssignments initial
  have ha:=NLAQuotientPolynomialPackingCalls.setup_execution 0 1 setupAssignments (by decide)
    rfl initial hp
  have hca : Cached m b source output 0 a := by
    have h:=setup_cached m b source output {initial with pc:=0} hm hb hs ho
    exact cached_transfer _ _ _ _ _ _ _ h.1 (fun _ _=>rfl)
  have hA0 : a.indices 0=8*m*b := by
    exact (setup_cached m b source output {initial with pc:=0} hm hb hs ho).2.1
  have hA16 : a.indices 16=output := by
    exact (setup_cached m b source output {initial with pc:=0} hm hb hs ho).2.2
  obtain ⟨ticks,z,he,hh,_hzpc,hz,hf,_hcount,hi,hr,ht⟩:=
    NLAZeroWordArray.zeroProgram_correct (8*m*b) output {a with pc:=0} rfl hA0 hA16
  let final:=callResult 1 2 z
  have hez : execute packingProgram (ticks+1) a=some final :=
    execute_call 1 2 NLAZeroWordArray.zeroProgram (by decide) rfl a z (by rfl) ticks he hh
  refine ⟨setupAssignments.length+1+(ticks+1),final,?_,rfl,?_,?_⟩
  · rw [execute_add,ha,Option.bind_some]
    exact hez
  · refine ⟨?_,by omega,?_,?_,?_,?_⟩
    · exact cached_transfer _ _ _ _ _ a final hca (fun i hi'=>hi i (by omega))
    · intro r hri i hii
      have hw:=table_word_bound m b r i hri hii
      have hz0:=hz (2*(r*(2*b)+i)) (by omega)
      have hz1:=hz (2*(r*(2*b)+i)+1) (by omega)
      have hval : readComplex final.memory output (r*(2*b)+i)=0 := by
        apply Complex.ext
        · exact hz0
        · exact hz1
      simpa [packedValue] using hval
    · intro x hx
      exact (hf x hx).trans (congrFun (prepared_memory 0 1 setupAssignments initial) x)
    · intro i hii
      have ht1:=hi i (by omega)
      change z.indices i=initial.indices i
      rw [ht1,prepared_indices]
      exact assignments_high setupAssignments (Or.inl rfl) initial i hii
    · intro i hii
      have ht1:=hr i (by omega)
      change z.registers i=initial.registers i
      exact ht1.trans (congrFun (prepared_reals 0 1 setupAssignments initial) i)
  · simp only [setupAssignments,List.length_cons,List.length_nil]
    nlinarith

end NLAQuotientPolynomialPackingSetup
