import BatchPart0
import BatchPart1
import BatchPart2
import BatchPart3
import BatchPart4
import BatchPart5
import BatchPart6
import BatchPart7

namespace Graceful15.FormalSearch.BitTree.Batch
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem all_segments : ∀ b : Fin 64, segment b.val = true
  | ⟨0, _⟩ => segment0
  | ⟨1, _⟩ => segment1
  | ⟨2, _⟩ => segment2
  | ⟨3, _⟩ => segment3
  | ⟨4, _⟩ => segment4
  | ⟨5, _⟩ => segment5
  | ⟨6, _⟩ => segment6
  | ⟨7, _⟩ => segment7
  | ⟨8, _⟩ => segment8
  | ⟨9, _⟩ => segment9
  | ⟨10, _⟩ => segment10
  | ⟨11, _⟩ => segment11
  | ⟨12, _⟩ => segment12
  | ⟨13, _⟩ => segment13
  | ⟨14, _⟩ => segment14
  | ⟨15, _⟩ => segment15
  | ⟨16, _⟩ => segment16
  | ⟨17, _⟩ => segment17
  | ⟨18, _⟩ => segment18
  | ⟨19, _⟩ => segment19
  | ⟨20, _⟩ => segment20
  | ⟨21, _⟩ => segment21
  | ⟨22, _⟩ => segment22
  | ⟨23, _⟩ => segment23
  | ⟨24, _⟩ => segment24
  | ⟨25, _⟩ => segment25
  | ⟨26, _⟩ => segment26
  | ⟨27, _⟩ => segment27
  | ⟨28, _⟩ => segment28
  | ⟨29, _⟩ => segment29
  | ⟨30, _⟩ => segment30
  | ⟨31, _⟩ => segment31
  | ⟨32, _⟩ => segment32
  | ⟨33, _⟩ => segment33
  | ⟨34, _⟩ => segment34
  | ⟨35, _⟩ => segment35
  | ⟨36, _⟩ => segment36
  | ⟨37, _⟩ => segment37
  | ⟨38, _⟩ => segment38
  | ⟨39, _⟩ => segment39
  | ⟨40, _⟩ => segment40
  | ⟨41, _⟩ => segment41
  | ⟨42, _⟩ => segment42
  | ⟨43, _⟩ => segment43
  | ⟨44, _⟩ => segment44
  | ⟨45, _⟩ => segment45
  | ⟨46, _⟩ => segment46
  | ⟨47, _⟩ => segment47
  | ⟨48, _⟩ => segment48
  | ⟨49, _⟩ => segment49
  | ⟨50, _⟩ => segment50
  | ⟨51, _⟩ => segment51
  | ⟨52, _⟩ => segment52
  | ⟨53, _⟩ => segment53
  | ⟨54, _⟩ => segment54
  | ⟨55, _⟩ => segment55
  | ⟨56, _⟩ => segment56
  | ⟨57, _⟩ => segment57
  | ⟨58, _⟩ => segment58
  | ⟨59, _⟩ => segment59
  | ⟨60, _⟩ => segment60
  | ⟨61, _⟩ => segment61
  | ⟨62, _⟩ => segment62
  | ⟨63, _⟩ => segment63
  | ⟨r+64, h⟩ => by omega

def excluded (code : Fin 4096) := (masks.getD (code.val / 64) 0).testBit (code.val % 64)

theorem excludes (code : Fin 4096) (h : excluded code = true) (s : Realization 20 150 15) :
    ¬ Fits s (prefixPins 150 6 code.val) := by
  have hold := all_segments ⟨code.val/64, by have := code.isLt; omega⟩
  have hr : code.val % 64 < 64 := Nat.mod_lt _ (by decide)
  have hno := slice_excludes (n:=20) (m:=150) (k:=15) (fixed:=6) (extra:=20)
    (first:=64*(code.val/64)) (width:=64) hold hr h s
  simpa only [Nat.div_add_mod] using hno

end Graceful15.FormalSearch.BitTree.Batch
