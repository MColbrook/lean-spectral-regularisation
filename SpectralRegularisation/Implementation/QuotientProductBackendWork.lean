module

public import SpectralRegularisation.Implementation.QuotientProductCompiledWork
public import SpectralRegularisation.Implementation.NewtonStepMachineWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductBackend
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLARootProductRegisterCertificate
open NLAQuotientProductWrapperRuntime NLAQuotientProductCompiled

theorem product_backend : NLANewtonStepMachine.ProductBackend compiledProgram scratchWords clock := by
 constructor
 · exact compiled_nonempty
 · intro before after stop P a b out p q s hpos hp hq hA hB hpc hP hPone ha hb ho hscratch hwA hwB
   let u : MachineState:={s with pc:=0}
   obtain ⟨ticks,z,he,hh,hpcz,hr,hi,hclock⟩:=
    compiled_correct P a b out p q u hp hq hA hB rfl hP ha hb ho hwA hwB
   have hstart : relocateState before.length u=s := by
    change {s with pc:=before.length+0}=s
    rw [Nat.add_zero,←hpc]
   have hec:=embedProgram_execute before compiledProgram after stop ticks u z he
   rw [hstart] at hec
   have hstop:=embedProgram_halt_target before compiledProgram after stop z hh
   let f:=relocateState before.length z
   refine ⟨ticks,f,hec,hstop,?_,?_,?_,hi,hr.effect.reals,hclock⟩
   · change before.length+z.pc=before.length+compiledProgram.length-1
     rw [hpcz]
     have hh:=compiled_nonempty
     omega
   · intro i hii
     exact hr.values i (by omega)
   · exact hr.effect.memory

end NLAQuotientProductBackend
