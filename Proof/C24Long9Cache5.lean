module
public meta import Lean.PrivateName
import all C28Long9Cache12
import all C24LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC24Long9
open C28LongRuleData C24LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C24Long9Cache5Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 9≤9 := by decide

private abbrev r178 : Rule 9 :=
  C24Long9Cache5Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.r556
private theorem ready178 : r178.valid (C28ChordBounds.chord 174225901101657560382789293674427826044938)=true :=
  C24Long9Cache5Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.ready556
theorem value178 : Target.{u} 9 21 13 174225901101657560382789293674427826044938 174228559618497442240733640806054529598462 :=
  C24LongNumeric.leaf r178 (by decide) (by decide) (by decide) ready178 (by decide +kernel) (by decide +kernel)
private def r179 : Rule 9 := ⟨1,654820258320,7,124076833,1,7,[⟨(1,2),10477124135440⟩,⟨(1,3),10477124074000⟩,⟨(1,4),10477124588080⟩,⟨(1,5),10477072833040⟩,⟨(1,6),10477205013040⟩,⟨(1,7),10478132012080⟩,⟨(2,3),10477124166160⟩,⟨(2,4),10477120955440⟩,⟨(2,6),10477205931280⟩,⟨(3,4),10477124596240⟩,⟨(3,5),10477130433040⟩,⟨(3,6),10477206914320⟩,⟨(3,7),10478164468240⟩,⟨(4,5),10477130494480⟩,⟨(4,6),10477208146480⟩,⟨(4,7),10478180001040⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩],[⟨[⟨(2,5),654820258320,2,5⟩],[]⟩,⟨[⟨(2,7),654817051920,5,7⟩],[]⟩,⟨[⟨(5,7),654820258320,5,7⟩],[]⟩]⟩
private theorem ready179 : r179.valid (C28ChordBounds.chord 174225901101657560382789293674702703951882)=true :=
  C28LongCover.complete r179 (C28ChordBounds.chord 174225901101657560382789293674702703951882) (by decide +kernel) (C28LongCover.check_sound r179 (by decide +kernel))
theorem value179 : Target.{u} 9 21 13 174225901101657560382789293674702703951882 174228559618497442240733640806329407505406 :=
  C24LongNumeric.leaf r179 (by decide) (by decide) (by decide) ready179 (by decide +kernel) (by decide +kernel)
private def r180 : Rule 9 := ⟨1,654820258320,7,140854049,1,8,[⟨(1,2),10477124135440⟩,⟨(1,3),10477124074000⟩,⟨(1,4),10477124588080⟩,⟨(1,5),10477130294320⟩,⟨(1,6),10475868078640⟩,⟨(1,8),10488702648880⟩,⟨(2,3),10477124166160⟩,⟨(2,6),10475738125360⟩,⟨(2,8),10488901887760⟩,⟨(3,4),10477124596240⟩,⟨(3,5),10477130433040⟩,⟨(3,6),10475731774000⟩,⟨(3,8),10489153546000⟩,⟨(4,5),10477130494480⟩,⟨(4,8),10489474519600⟩,⟨(5,6),10477209137680⟩,⟨(5,8),10489760392240⟩],[⟨[⟨(2,4),654820258320,2,4⟩,⟨(2,5),654820258320,2,5⟩,⟨(6,8),654820258320,6,8⟩],[⟨(2,4),(2,5),1,10477131441200⟩,⟨(2,4),(6,8),1,10494334379056⟩,⟨(2,5),(6,8),2,167909350069296⟩]⟩,⟨[⟨(4,6),654820258320,4,6⟩],[]⟩]⟩
private theorem ready180 : r180.valid (C28ChordBounds.chord 174225901101657560382789293674427832336394)=true :=
  C28LongCover.complete r180 (C28ChordBounds.chord 174225901101657560382789293674427832336394) (by decide +kernel) (C28LongCover.check_sound r180 (by decide +kernel))
theorem value180 : Target.{u} 9 21 13 174225901101657560382789293674427832336394 174228559618497442240733640806329415894014 :=
  C24LongNumeric.leaf r180 (by decide) (by decide) (by decide) ready180 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC24Long9
