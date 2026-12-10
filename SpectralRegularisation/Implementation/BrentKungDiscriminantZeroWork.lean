module

public import SpectralRegularisation.Implementation.BrentKungDiscriminantReductionWork

@[expose] public section
noncomputable section
namespace NLABrentKungDiscriminantZero
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree NLAExternalUniformMatrixBackend
  NLABrentKungDiscriminantProgram NLABrentKungDiscriminantSetup

/-- The executed q=0 branch writes the literal polynomial1 in fresh memory;
its parameter-independent nonzero scale is the original discriminant. -/
theorem zero_phase (backend : UniformBackend) (power : ℕ) (p : Polynomial ℂ) (hp : p.Monic) (hsep : p.Separable)
 (initial : MachineState) (hpc : initial.pc=address backend power 3) :
 ∃ (c : ℂ) (final : MachineState),c≠0 ∧
 (∀ t,(p-C t*(0:Polynomial ℂ)).discr=c*(1:Polynomial ℂ).eval t) ∧
 execute (discriminantProgram backend power) 14 initial=some final ∧ final.pc=address backend power 20 ∧ Halted (discriminantProgram backend power) final ∧
 final.indices 0=1 ∧ final.indices 16=initial.indices 33108 ∧ final.indices 17=initial.indices 33108+2 ∧
 (∀ i<1,readComplex final.memory (final.indices 16) i=(1:Polynomial ℂ).coeff i) ∧
 (∀ x,x < initial.indices 33108 ∨ initial.indices 33108+2≤x → final.memory x=initial.memory x) ∧
 (∀ r,34532≤r → final.indices r=initial.indices r) ∧
 (∀ r,70≤r → final.registers r=initial.registers r) := by
 obtain ⟨c,hc,hIdentity⟩:=NLABrentKungPencilAlgebra.zero_denominator_scale p hp hsep
 let args:=prepared backend power 3 4 zeroAssignments initial
 have hArgsRun:=setup_execution backend power 3 4 zeroAssignments (by decide) rfl initial hpc
 have hArgsMem : args.memory=initial.memory:=prepared_memory _ _ _ _ _ _
 obtain ⟨hValue,hPointer⟩:=zero_values backend power initial
 have hArgValue : args.indices 29300=1:=hValue
 have hArgPointer : args.indices 16=initial.indices 33108:=hPointer
 let result:=NLABrentKungScalarOutput.scalarResult {args with pc:=0}
 let final:=callResult backend power 4 20 result
 have hRun:=execute_call backend power 4 20 NLABrentKungScalarOutput.scalarProgram (by decide) rfl args result rfl 9
   (NLABrentKungScalarOutput.scalarProgram_execute {args with pc:=0} rfl)
   (NLABrentKungScalarOutput.scalarProgram_halted {args with pc:=0})
 obtain ⟨hCount,hOut,hEnd,hWords⟩:=NLABrentKungScalarOutput.scalarResult_output {args with pc:=0}
 have hFinalPointer : final.indices 16=initial.indices 33108 := hOut.trans hPointer
 refine ⟨c,final,hc,hIdentity,?_,rfl,root_halted backend power final rfl,hCount,hFinalPointer,?_,?_,?_,?_,?_⟩
 · change execute (discriminantProgram backend power) ((zeroAssignments.length+1)+(9+1)) initial=some final
   rw [execute_add,hArgsRun,Option.bind_some,hRun]
 · exact hEnd.trans (congrArg (fun x=>x+2) hPointer)
 · intro i hi
   rw [hFinalPointer]
   change readComplex result.memory (initial.indices 33108) i=(1:Polynomial ℂ).coeff i
   have hw:=hWords i hi
   change readComplex result.memory (args.indices 16) i=(C (args.indices 29300:ℂ)).coeff i at hw
   simpa only [hArgPointer,hArgValue,Nat.cast_one,map_one] using hw
 · intro x hx
   exact (NLABrentKungScalarOutput.scalarResult_memory {args with pc:=0} x
     (by change x<args.indices 16 ∨ args.indices 16+2≤x;rwa [hArgPointer])).trans (congrFun hArgsMem x)
 · intro r hr
   exact (NLABrentKungScalarOutput.scalarResult_indices {args with pc:=0} r (by omega)).trans
     (prepared_index backend power 3 4 r zeroAssignments initial
       (by simp [zeroAssignments,NLANaturalIndexCode.destination];omega))
 · intro r hr
   exact (NLABrentKungScalarOutput.scalarResult_registers {args with pc:=0} r (by omega)).trans
     (congrFun (prepared_registers backend power 3 4 zeroAssignments initial) r)

end NLABrentKungDiscriminantZero
