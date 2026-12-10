module

/- Attributed source port of BatchedCoreCrossPackingDataWork; original pinned source SHA256 4bce266699af53bfe93662e86aedbbcdcec0128c84bacb96a0081f8b9a9e548d. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreCrossPackingProgramWork
public import SpectralRegularisation.Implementation.NaturalIndexSSAWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedCoreCrossPackingData
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientBatchedCoreCrossPackingProgram

structure Cached (a b g h vs ws vo wo : ℕ) (s : MachineState) : Prop where
  rowsV : s.indices 12500=a
  rowsW : s.indices 12501=b
  channels : s.indices 12502=g
  half : s.indices 12503=h
  vSource : s.indices 12504=vs
  wSource : s.indices 12505=ws
  vOutput : s.indices 12506=vo
  wOutput : s.indices 12507=wo
  vEntries : s.indices 12508=a*g
  wEntries : s.indices 12509=b*g
  vWords : s.indices 12510=4*h*(a*g)
  wWords : s.indices 12511=4*h*(b*g)
  doubledChannels : s.indices 12512=2*g
  zero : s.indices 12513=0
  halfWords : s.indices 12514=2*h
  stride : s.indices 12515=4*h

theorem setup_safe : NLANaturalIndexSSA.Safe setupAssignments := by decide

theorem setup_cached (a b g h vs ws vo wo : ℕ) (s : MachineState)
    (ha : s.indices 0=a) (hb : s.indices 1=b) (hg : s.indices 2=g) (hh : s.indices 3=h)
    (hvs : s.indices 15=vs) (hws : s.indices 16=ws)
    (hvo : s.indices 17=vo) (hwo : s.indices 18=wo) :
    Cached a b g h vs ws vo wo (run setupAssignments s) := by
  let t := run setupAssignments s
  have eqn := NLANaturalIndexSSA.run_equations setupAssignments setup_safe s
  have keep (i : ℕ) (hi : i<12500) : t.indices i=s.indices i := by
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega
  have addEq (d l r : ℕ) (hm : Assignment.add d l r ∈ setupAssignments) :
      t.indices d=t.indices l+t.indices r := eqn (.add d l r) hm
  have mulEq (d l r : ℕ) (hm : Assignment.mul d l r ∈ setupAssignments) :
      t.indices d=t.indices l*t.indices r := eqn (.mul d l r) hm
  have h0 : t.indices 12513=0 := eqn (.literal 12513 0) (by simp [setupAssignments])
  have hA : t.indices 12500=a := by simpa only [keep 0 (by omega),ha,h0,Nat.add_zero] using addEq 12500 0 12513 (by simp [setupAssignments])
  have hB : t.indices 12501=b := by simpa only [keep 1 (by omega),hb,h0,Nat.add_zero] using addEq 12501 1 12513 (by simp [setupAssignments])
  have hG : t.indices 12502=g := by simpa only [keep 2 (by omega),hg,h0,Nat.add_zero] using addEq 12502 2 12513 (by simp [setupAssignments])
  have hH : t.indices 12503=h := by simpa only [keep 3 (by omega),hh,h0,Nat.add_zero] using addEq 12503 3 12513 (by simp [setupAssignments])
  have hVS : t.indices 12504=vs := by simpa only [keep 15 (by omega),hvs,h0,Nat.add_zero] using addEq 12504 15 12513 (by simp [setupAssignments])
  have hWS : t.indices 12505=ws := by simpa only [keep 16 (by omega),hws,h0,Nat.add_zero] using addEq 12505 16 12513 (by simp [setupAssignments])
  have hVO : t.indices 12506=vo := by simpa only [keep 17 (by omega),hvo,h0,Nat.add_zero] using addEq 12506 17 12513 (by simp [setupAssignments])
  have hWO : t.indices 12507=wo := by simpa only [keep 18 (by omega),hwo,h0,Nat.add_zero] using addEq 12507 18 12513 (by simp [setupAssignments])
  have hVE : t.indices 12508=a*g := by simpa only [hA,hG] using mulEq 12508 12500 12502 (by simp [setupAssignments])
  have hWE : t.indices 12509=b*g := by simpa only [hB,hG] using mulEq 12509 12501 12502 (by simp [setupAssignments])
  have h2 : t.indices 12514=2*h := by simpa only [hH,two_mul] using addEq 12514 12503 12503 (by simp [setupAssignments])
  have h4 : t.indices 12515=4*h := by
    have he := addEq 12515 12514 12514 (by simp [setupAssignments])
    rw [h2] at he
    nlinarith
  refine ⟨hA,hB,hG,hH,hVS,hWS,hVO,hWO,hVE,hWE,?_,?_,?_,h0,h2,h4⟩
  · have he := mulEq 12510 12508 12515 (by simp [setupAssignments])
    simpa only [hVE,h4,mul_comm] using he
  · have he := mulEq 12511 12509 12515 (by simp [setupAssignments])
    simpa only [hWE,h4,mul_comm] using he
  · simpa only [hG,two_mul] using addEq 12512 12502 12502 (by simp [setupAssignments])

theorem cached_transfer (a b g h vs ws vo wo : ℕ) (s t : MachineState)
    (hc : Cached a b g h vs ws vo wo s)
    (hi : ∀ i, 12500 ≤ i → t.indices i=s.indices i) : Cached a b g h vs ws vo wo t := by
  rcases hc with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩
  constructor <;> first | exact (hi _ (by omega)).trans (by assumption)

theorem settings_execute (assignments : List Assignment) (blockId next : ℕ)
    (hb : blockId<7) (hBlock : block blockId=call blockId next (NLANaturalIndexCode.program assignments))
    (hWrites : ∀ x∈assignments, destination x<12500) (s : MachineState)
    (hpc : s.pc=address blockId) :
    ∃ t, execute packingProgram (assignments.length+1) s=some t ∧ t.pc=address next ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 12500 ≤ i → t.indices i=s.indices i) ∧
      t.indices=(run assignments {s with pc:=0}).indices := by
  let u := run assignments {s with pc:=0}
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc:=0} rfl
  refine ⟨callResult blockId next u,execute_call blockId next _ hb hBlock s u hpc _ he hh,rfl,
    run_memory assignments _,run_reals assignments _,?_,rfl⟩
  intro i hi
  change (run assignments {s with pc:=0}).indices i=s.indices i
  apply run_index_outside
  intro x hx
  have hw := hWrites x hx
  omega

end NLAFFTClientBatchedCoreCrossPackingData
