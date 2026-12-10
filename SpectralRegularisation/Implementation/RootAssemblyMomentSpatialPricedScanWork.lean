module

public import SpectralRegularisation.Implementation.RootBatchPackedSignScanControlWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed
open scoped BigOperators

/-- Execute a fixed body through the actual rank and limit words. A failed or absent body cannot supply the step premise. -/
theorem scan_by_local_price (rank limit n:ℕ)(body:Program)(I:ℕ→MachineState→Prop)(fee:ℕ→ℕ)
   (step:∀ j s,j<n → I j s → s.indices rank=j → s.indices limit=n →
     ∃ t f,execute body t {s with pc:=0}=some f ∧ Halted body f ∧ t≤fee j ∧
       I (j+1) f ∧ f.indices rank=j+1 ∧ f.indices limit=n)
   (s:MachineState)(start:I 0 s)(zero:s.indices rank=0)(len:s.indices limit=n):
   ∃ t f,execute (Scan.code rank limit body) t {s with pc:=0}=some {f with pc:=Scan.finish body} ∧
    Halted (Scan.code rank limit body) {f with pc:=Scan.finish body} ∧
    t≤(∑ j∈Finset.range n,(fee j+2))+1 ∧ I n f ∧ f.indices rank=n ∧ f.indices limit=n:=by
  let C:=fun j=>∑ i∈Finset.range j,(fee i+2)
  have run (remaining j:ℕ)(a:MachineState)(count:j+remaining=n)(ia:I j a)(ar:a.indices rank=j)(al:a.indices limit=n):
      ∃t f,execute (Scan.code rank limit body) t {a with pc:=0}=some {f with pc:=Scan.finish body} ∧
      Halted (Scan.code rank limit body) {f with pc:=Scan.finish body} ∧ C j+t≤C n+1 ∧ I n f ∧ f.indices rank=n ∧ f.indices limit=n:=by
    induction remaining generalizing j a with
    | zero =>
      have jn:j=n:=by omega
      rw [jn] at ia ar ⊢
      have halt:¬a.indices rank<a.indices limit:=by rw [ar,al];omega
      exact ⟨1,a,by simp [execute,DeterministicSpectralRegularisation.step,Scan.code,Scan.header,embedProgram,halt],
        Scan.stopped _ _ _ _,le_rfl,ia,ar,al⟩
    | succ rem ih =>
      obtain ⟨t,f,bodyRun,hb,cost,next,fr,fl⟩:=step j a (by omega) ia ar al
      have once:=Scan.once (x:=rank) (y:=limit) (by rw [ar,al];omega) bodyRun hb
      obtain ⟨u,g,rest,hg,price,done,gr,gl⟩:=ih (j+1) f (by omega) next fr fl
      have budget:C (j+1)=C j+(fee j+2):=Finset.sum_range_succ _ _
      exact ⟨1+t+1+u,g,by rw [execute_add,once,Option.bind_some,rest],hg,by omega,done,gr,gl⟩
  obtain ⟨t,f,ex,hh,cost,all,ri,li⟩:=run n 0 s (by omega) start zero len
  exact ⟨t,f,ex,hh,by simpa [C] using cost,all,ri,li⟩
end NLARootBatch.MomentConstruction
end
