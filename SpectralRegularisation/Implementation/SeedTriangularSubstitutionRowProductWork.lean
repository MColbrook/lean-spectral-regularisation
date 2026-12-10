module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionRowDotWork

@[expose] public section

/-! Actual scalar inversion and product close the ordinary substitution row.
The nonzero divisor is a condition on the initial T/nu words; the preceding
stage computes that same divisor in memory before the guarded divisions. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionRowProduct
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAComplexSelectionMemory
  NLASeedTriangularSubstitutionRowProgram NLASeedTriangularSubstitutionRowParameters
  NLASeedTriangularSubstitutionRowDot NLASeedTriangularSubstitutionMemory

structure CoreResult (initial current : MachineState) : Prop where
  entry : word current.memory (initial.indices 101003)
      (initial.indices 101101*initial.indices 101000+initial.indices 101100)=
    rowDot initial.memory (initial.indices 101000) (initial.indices 101001) (initial.indices 101003)
      (initial.indices 101101) (initial.indices 101100)/divisor initial
  memory : ∀ x,x≠initial.indices 101003+2*(initial.indices 101101*initial.indices 101000+initial.indices 101100) →
    x≠initial.indices 101003+2*(initial.indices 101101*initial.indices 101000+initial.indices 101100)+1 →
    (x < initial.indices 101004 ∨ initial.indices 101004+4 ≤ x) → current.memory x=initial.memory x

theorem inverse_product_execution (initial prepared : MachineState) (hp : prepared.pc=address 3)
    (h : PreparedResult initial prepared) (hz : divisor initial≠0) :
    ∃ final,execute rowProgram 39 prepared=some final ∧ Halted rowProgram final ∧
      final.pc=address 7 ∧ CoreResult initial final := by
  let inverseRaw:=run inverseAssignments {prepared with pc:=0}
  let inverseReady:=callResult 3 4 inverseRaw
  have hiRaw:=program_correct inverseAssignments {prepared with pc:=0} rfl
  have heInverseSetup : execute rowProgram 3 prepared=some inverseReady :=
    execute_call 3 4 (program inverseAssignments) (by decide) rfl prepared inverseRaw hp 2 hiRaw.1 hiRaw.2.1
  have hiABI:=inverse_abi h.pointers
  have hi16 : inverseReady.indices 16=initial.indices 101004+2 := hiABI.1
  have hi17 : inverseReady.indices 17=initial.indices 101004+2 := hiABI.2
  have hiP : Pointers initial inverseReady :=
    h.pointers.transfer (fun r hr=>inverse_index_frame _ r hr)
  have hiMemory : inverseReady.memory=prepared.memory := run_memory inverseAssignments {prepared with pc:=0}
  have hiNonzero : NLAComplexScalarInverse.complexWord inverseReady.memory (inverseReady.indices 16)≠0 := by
    change word inverseReady.memory (inverseReady.indices 16) 0≠0
    rw [hi16,hiMemory,h.denominator]
    exact hz
  obtain ⟨invertedRaw,heInverseRaw,hhInverse,hpcInverse,hInverseWord,hInverseMemory,hInverseIndices,hInverseReals⟩:=
    NLAComplexScalarInverse.scalarInverseProgram_correct {inverseReady with pc:=0} rfl hiNonzero
  let inverted:=callResult 4 5 invertedRaw
  have heInverse : execute rowProgram 15 inverseReady=some inverted :=
    execute_call 4 5 NLAComplexScalarInverse.scalarInverseProgram (by decide) rfl
      inverseReady invertedRaw rfl 14 heInverseRaw hhInverse
  have hInvP : Pointers initial inverted :=
    hiP.transfer (fun r hr=>hInverseIndices r (by omega) (by omega))
  have hInvWord : word inverted.memory (initial.indices 101004+2) 0=(divisor initial)⁻¹ := by
    change word inverted.memory (inverseReady.indices 17) 0=
      (word inverseReady.memory (inverseReady.indices 16) 0)⁻¹ at hInverseWord
    rw [hi17,hi16,hiMemory,h.denominator] at hInverseWord
    exact hInverseWord
  have hInvMemory (x : ℕ) (h0 : x≠initial.indices 101004+2) (h1 : x≠initial.indices 101004+3) :
      inverted.memory x=prepared.memory x := by
    have hm:=hInverseMemory x (by change x≠inverseReady.indices 17;rw [hi17];exact h0)
      (by change x≠inverseReady.indices 17+1;rw [hi17];simpa only [Nat.add_assoc] using h1)
    exact hm.trans (congrFun hiMemory x)
  have hInvNumerator : word inverted.memory (initial.indices 101004) 0=
      rowDot initial.memory (initial.indices 101000) (initial.indices 101001) (initial.indices 101003)
        (initial.indices 101101) (initial.indices 101100) := by
    have hw : word inverted.memory (initial.indices 101004) 0=word prepared.memory (initial.indices 101004) 0 := by
      apply Complex.ext
      · exact hInvMemory _ (by omega) (by omega)
      · exact hInvMemory _ (by omega) (by omega)
    exact hw.trans h.numerator
  let productRaw:=run productAssignments {inverted with pc:=0}
  let productReady:=callResult 5 6 productRaw
  have hpRaw:=program_correct productAssignments {inverted with pc:=0} rfl
  have heProductSetup : execute rowProgram 4 inverted=some productReady :=
    execute_call 5 6 (program productAssignments) (by decide) rfl inverted productRaw rfl 3 hpRaw.1 hpRaw.2.1
  have hpABI:=product_abi hInvP
  have hp16 : productReady.indices 16=initial.indices 101004 := hpABI.1
  have hp17 : productReady.indices 17=initial.indices 101004+2 := hpABI.2.1
  have hp18 : productReady.indices 18=initial.indices 101003+
      2*(initial.indices 101101*initial.indices 101000+initial.indices 101100) := hpABI.2.2
  have hpMemory : productReady.memory=inverted.memory := run_memory productAssignments {inverted with pc:=0}
  obtain ⟨finalRaw,heProductRaw,hhProduct,hpcProduct,hProductWord,hProductMemory,hProductIndices,hProductReals⟩:=
    NLAComplexScalarProduct.scalarProductProgram_correct {productReady with pc:=0} rfl
  let final:=callResult 6 7 finalRaw
  have heProduct : execute rowProgram 17 productReady=some final :=
    execute_call 6 7 NLAComplexScalarProduct.scalarProductProgram (by decide) rfl
      productReady finalRaw rfl 16 heProductRaw hhProduct
  have he01:=NLAScalarTrialSelector.execute_trans rowProgram 3 15 prepared inverseReady inverted heInverseSetup heInverse
  have he02:=NLAScalarTrialSelector.execute_trans rowProgram _ 4 prepared inverted productReady he01 heProductSetup
  have heAll:=NLAScalarTrialSelector.execute_trans rowProgram _ 17 prepared productReady final he02 heProduct
  refine ⟨final,by simpa only [show 3+15+4+17=39 by decide] using heAll,program_halted _ rfl,rfl,⟨?_,?_⟩⟩
  · change word final.memory (productReady.indices 18) 0=
      word productReady.memory (productReady.indices 16) 0*word productReady.memory (productReady.indices 17) 0 at hProductWord
    rw [hp18,hp16,hp17,hpMemory,hInvNumerator,hInvWord] at hProductWord
    have hs : word final.memory (initial.indices 101003+
        2*(initial.indices 101101*initial.indices 101000+initial.indices 101100)) 0=
        word final.memory (initial.indices 101003)
          (initial.indices 101101*initial.indices 101000+initial.indices 101100) := by
      apply Complex.ext <;> simp only [word,Nat.mul_zero,Nat.add_zero]
    rw [hs] at hProductWord
    simpa only [div_eq_mul_inv] using hProductWord
  · intro x h0 h1 hx
    have hm:=hProductMemory x (by change x≠productReady.indices 18;rw [hp18];exact h0)
      (by change x≠productReady.indices 18+1;rw [hp18];exact h1)
    have his : x≠initial.indices 101004+2 ∧ x≠initial.indices 101004+3 := by
      rcases hx with hx|hx <;> omega
    exact hm.trans ((congrFun hpMemory x).trans ((hInvMemory x his.1 his.2).trans (h.memory x hx)))

end NLASeedTriangularSubstitutionRowProduct
end
