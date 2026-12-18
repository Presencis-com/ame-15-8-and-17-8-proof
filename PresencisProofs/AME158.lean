module

public import PresencisProofs.GF8AME
public import PresencisProofs.AME158Chunk0
public import PresencisProofs.AME158Chunk1
public import PresencisProofs.AME158Chunk2
public import PresencisProofs.AME158Chunk3
public import PresencisProofs.AME158Chunk4
public import PresencisProofs.AME158Chunk5
public import PresencisProofs.AME158Chunk6
public import PresencisProofs.AME158Chunk7

/-!
# Formal Proof of `OpenQuantumProblem35.ame_15_8 : ExistsAME 15 8`

Combines the 8 parallel kernel-checked chunks (429 canonical `C_15`-circulant
left-inverse certificates over `GF(8) = F_2[x]/(x^3 + x + 1)` covering all
`C(15, 7) = 6,435` seven-party bipartitions) via `existsAME_of_circulant_certs`.
Zero `sorry`, zero `native_decide`, standard axioms only.
-/

@[expose] public section

namespace PresencisGF8AME

def row0_15 : List F8 :=
  [.f0, .f1, .f4, .f2, .f6, .f6, .f4, .f2, .f2, .f4, .f6, .f6, .f2, .f4, .f1]

def allCerts15 : List CutCert :=
  AME158Chunk0Certs ++ AME158Chunk1Certs ++ AME158Chunk2Certs ++ AME158Chunk3Certs ++
  AME158Chunk4Certs ++ AME158Chunk5Certs ++ AME158Chunk6Certs ++ AME158Chunk7Certs

lemma row0_15_sym : ∀ i j : Fin 15, circEntry 15 row0_15 i.1 j.1 = circEntry 15 row0_15 j.1 i.1 := by
  decide

set_option maxRecDepth 2000000 in
lemma allCerts15_len : allCerts15.length * 15 = Nat.choose 15 (15 / 2) := by
  simp only [allCerts15, List.length_append]
  decide

set_option maxRecDepth 2000000 in
lemma allCerts15_strict : checkCertListMasksStrict allCerts15 = true := by
  decide

lemma allCerts15_ok : allCerts15.all (checkOneCert 15 (15 / 2) row0_15) = true := by
  simp only [allCerts15, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨AME158Chunk0_ok, AME158Chunk1_ok⟩, AME158Chunk2_ok⟩, AME158Chunk3_ok⟩,
    AME158Chunk4_ok⟩, AME158Chunk5_ok⟩, AME158Chunk6_ok⟩, AME158Chunk7_ok⟩

end PresencisGF8AME

namespace OpenQuantumProblem35

/-- Machine-checked proof of `AME(15, 8)` via the symmetric `C_15` circulant graph state
over `GF(8) = F_2[x]/(x^3 + x + 1)` with first row
`[0, 1, 4, 2, 6, 6, 4, 2, 2, 4, 6, 6, 2, 4, 1]`. -/
theorem ame_15_8 : ExistsAME 15 8 :=
  PresencisGF8AME.existsAME_of_circulant_certs
    15 (by decide) (by decide)
    PresencisGF8AME.row0_15
    PresencisGF8AME.row0_15_sym
    PresencisGF8AME.allCerts15
    PresencisGF8AME.allCerts15_len
    PresencisGF8AME.allCerts15_strict
    PresencisGF8AME.allCerts15_ok

end OpenQuantumProblem35
