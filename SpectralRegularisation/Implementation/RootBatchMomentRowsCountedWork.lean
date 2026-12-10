module

public import SpectralRegularisation.Implementation.RootBatchExactHeadEnergyLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.MomentEmbed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode
open NLARootBatch.Gather NLAGeneralRectangularProductWords NLARootMixedQR
theorem counted_rows (body:Program)(cursor bound one n price:ℕ)
    (dc:cursor≠bound)(do1:cursor≠one)(I:ℕ→MachineState→Prop)(a:MachineState)
    (start:a.pc=0)(zero:a.indices cursor=0)(size:a.indices bound=n)(unit:a.indices one=1)(init:I 0 a)
    (step:∀ j (b:MachineState), j<n → b.pc=0 → b.indices cursor=j → b.indices bound=n → b.indices one=1 → I j b →
      ∃ t f,execute body t {b with pc:=0}=some f ∧ Halted body f ∧ t≤price ∧
        f.indices cursor=j ∧ f.indices bound=n ∧ f.indices one=1 ∧ I (j+1) (countedLoopBump (relocateState 1 f) cursor one 0))
    (move:∀ j (b:MachineState)(pos:ℕ),I j b → I j {b with pc:=pos}):
    ∃ t f,execute (code cursor bound one body) t a=some f ∧ Halted (code cursor bound one body) f ∧ t≤n*(price+2)+1 ∧ I n f:=by
  let p:=code cursor bound one body
  have next (j:ℕ) (b:MachineState) (lt:j<n) (pc:b.pc=0) (cur:b.indices cursor=j) (bd:b.indices bound=n) (u:b.indices one=1) (inv:I j b):
      ∃ t f,execute p t {b with pc:=1}=some f ∧ j*(price+2)+t+2≤(j+1)*(price+2) ∧
        p[f.pc]?=some (.indexAdd cursor cursor one 0) ∧ f.indices cursor=j ∧ f.indices bound=n ∧ f.indices one=1 ∧
        I (j+1) (countedLoopBump f cursor one 0):=by
    obtain ⟨t,f,run,halt,time,c,sz,v,done⟩:=step j b lt pc cur bd u inv
    obtain ⟨ex,hh⟩:=kernel_execute cursor bound one body {b with pc:=1} f rfl t run halt
    refine ⟨_,_,ex,?_,hh,c,sz,v,done⟩
    rw [Nat.add_mul,one_mul];omega
  obtain ⟨t,f,run,endAt,_,_,_,done,time⟩:=counted_by_cost p cursor bound one 0 1 (body.length+1) n
    (fun i=>i*(price+2)) dc do1 (guard_at ..) I next n 0 a (by omega) start zero size unit init
  exact ⟨_,_,run,code_halted _ _ _ _ _ endAt,by simpa using time,by simpa using move n {f with pc:=0} f.pc done⟩
end NLARootBatch.MomentEmbed
end
