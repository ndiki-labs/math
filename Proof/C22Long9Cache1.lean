module
public meta import Lean.PrivateName
import all C24Long9Cache4
import all C24Long9Cache5
import all C26Long9Cache1
import all C26Long9Cache15
import all C26Long9Cache16
import all C26Long9Cache26
import all C26Long9Cache4
import all C28Long9Cache1
import all C28Long9Cache12
import all C28Long9Cache3
import all C28Long9Cache4
import all C28Long9Cache5
import all C28Long9Cache6
import all C22LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC22Long9
open C28LongRuleData C22LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C22Long9Cache1Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 9≤9 := by decide

private def r36 : Rule 9 := ⟨2,654820258320,8,2271556112,0,8,[⟨(0,1),10477124133280⟩,⟨(0,3),10477124002720⟩,⟨(1,2),10477124135440⟩,⟨(1,5),10477072833040⟩,⟨(2,3),10477124166160⟩,⟨(2,5),10477130363920⟩,⟨(3,5),10477073224720⟩,⟨(3,7),10478164468240⟩,⟨(3,8),10413739958800⟩,⟨(5,6),10477209137680⟩,⟨(5,7),10478199911440⟩,⟨(5,8),10413775402000⟩,⟨(6,7),10478215770640⟩,⟨(6,8),10413791261200⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(3,6),654820258320,3,6⟩],[⟨(0,2),(3,6),1,10477223809696⟩]⟩]⟩
private theorem ready36 : r36.valid (C28ChordBounds.chord 174228559557649130214535101288754544115714)=true :=
  C28LongCover.complete r36 (C28ChordBounds.chord 174228559557649130214535101288754544115714) (by decide +kernel) (C28LongCover.check_sound r36 (by decide +kernel))
theorem value36 : Target.{u} 9 19 17 174228559557649130214535101288754544115714 174228559618497287498228712119396544021462 :=
  C22LongNumeric.leaf r36 (by decide) (by decide) (by decide) ready36 (by decide +kernel) (by decide +kernel)
private def r37 : Rule 9 := ⟨1,654820258320,5,484657,1,7,[⟨(1,3),10477073208400⟩,⟨(1,5),10477072833040⟩,⟨(1,6),10477204812880⟩,⟨(1,7),10478130767440⟩,⟨(3,5),10477073224720⟩,⟨(3,6),10477206901840⟩,⟨(3,7),10478164468240⟩,⟨(5,6),10477209137680⟩,⟨(5,7),10478199911440⟩,⟨(6,7),10478215770640⟩],[]⟩
private theorem ready37 : r37.valid (C28ChordBounds.chord 174225901101657560382789293674633983426594)=true :=
  C28LongCover.complete r37 (C28ChordBounds.chord 174225901101657560382789293674633983426594) (by decide +kernel) (C28LongCover.check_sound r37 (by decide +kernel))
theorem value37 : Target.{u} 9 19 17 174225901101657560382789293674633983426594 174228559618497287498228712119396544021494 :=
  C22LongNumeric.leaf r37 (by decide) (by decide) (by decide) ready37 (by decide +kernel) (by decide +kernel)
private abbrev r38 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache4 Erdos556External.TeamC28Long9.r213
private theorem ready38 : r38.valid (C28ChordBounds.chord 174225901101657560382789311688757615001602)=true :=
  C22Long9Cache1Imported% C28Long9Cache4 Erdos556External.TeamC28Long9.ready213
theorem value38 : Target.{u} 9 19 17 174225901101657560382789311688757615001602 174225901162505717666482922519674490717170 :=
  C22LongNumeric.leaf r38 (by decide) (by decide) (by decide) ready38 (by decide +kernel) (by decide +kernel)
private def r39 : Rule 9 := ⟨2,654820258320,9,40926266144,0,9,[⟨(0,2),10477090706080⟩,⟨(0,3),10477124002720⟩,⟨(0,4),10477120926880⟩,⟨(0,5),10477088359840⟩,⟨(2,3),10477124166160⟩,⟨(2,4),10477088949520⟩,⟨(2,5),10477090742800⟩,⟨(2,6),10477205931280⟩,⟨(2,7),10478146704400⟩,⟨(3,4),10477124596240⟩,⟨(4,5),10477130494480⟩,⟨(4,7),10478182347280⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(3,5),654820258320,3,5⟩],[]⟩,⟨[⟨(6,8),654820258320,6,8⟩,⟨(7,9),654820258320,7,9⟩],[⟨(6,8),(7,9),2,170942488916496⟩]⟩,⟨[⟨(6,9),654820258320,6,9⟩],[]⟩]⟩
private theorem ready39 : r39.valid (C28ChordBounds.chord 174225901101657560382789311688757617098754)=true :=
  C28LongCover.complete r39 (C28ChordBounds.chord 174225901101657560382789311688757617098754) (by decide +kernel) (C28LongCover.check_sound r39 (by decide +kernel))
theorem value39 : Target.{u} 9 19 17 174225901101657560382789311688757617098754 174225901162505717666482922519674492814322 :=
  C22LongNumeric.leaf r39 (by decide) (by decide) (by decide) ready39 (by decide +kernel) (by decide +kernel)
private abbrev r40 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache5 Erdos556External.TeamC28Long9.r244
private theorem ready40 : r40.valid (C28ChordBounds.chord 174228559557649130214535119302878175690754)=true :=
  C22Long9Cache1Imported% C28Long9Cache5 Erdos556External.TeamC28Long9.ready244
theorem value40 : Target.{u} 9 19 17 174228559557649130214535119302878175690754 174228559618497287498228730133795053503474 :=
  C22LongNumeric.leaf r40 (by decide) (by decide) (by decide) ready40 (by decide +kernel) (by decide +kernel)
private abbrev r41 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache5 Erdos556External.TeamC28Long9.r256
private theorem ready41 : r41.valid (C28ChordBounds.chord 174225901101657560382789311688757615001606)=true :=
  C22Long9Cache1Imported% C28Long9Cache5 Erdos556External.TeamC28Long9.ready256
theorem value41 : Target.{u} 9 19 17 174225901101657560382789311688757615001606 174228559618497287498228730133795053503478 :=
  C22LongNumeric.leaf r41 (by decide) (by decide) (by decide) ready41 (by decide +kernel) (by decide +kernel)
private abbrev r42 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache3 Erdos556External.TeamC28Long9.r151
private theorem ready42 : r42.valid (C28ChordBounds.chord 174225901101657715125294204346893467910146)=true :=
  C22Long9Cache1Imported% C28Long9Cache3 Erdos556External.TeamC28Long9.ready151
theorem value42 : Target.{u} 9 19 17 174225901101657715125294204346893467910146 174228559577932623028707933475290390201330 :=
  C22LongNumeric.leaf r42 (by decide) (by decide) (by decide) ready42 (by decide +kernel) (by decide +kernel)
private def r43 : Rule 9 := ⟨2,654820258320,9,40926261776,0,9,[⟨(0,1),10477124133280⟩,⟨(0,3),10477124002720⟩,⟨(1,2),10477124135440⟩,⟨(2,3),10477124166160⟩,⟨(2,5),10477130363920⟩,⟨(2,6),10476878705680⟩,⟨(3,6),10464006910480⟩,⟨(3,7),10463991181840⟩,⟨(5,6),10477209137680⟩,⟨(5,9),10606010970640⟩,⟨(6,7),10478215770640⟩,⟨(6,8),10490043707920⟩,⟨(6,9),10610037502480⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(5,7),654820258320,5,7⟩],[]⟩,⟨[⟨(5,8),654820258320,5,8⟩,⟨(7,9),654820258320,7,9⟩],[⟨(5,8),(7,9),2,170932627059216⟩]⟩]⟩
private theorem ready43 : r43.valid (C28ChordBounds.chord 174225901101657715130016570829763113123842)=true :=
  C28LongCover.complete r43 (C28ChordBounds.chord 174225901101657715130016570829763113123842) (by decide +kernel) (C28LongCover.check_sound r43 (by decide +kernel))
theorem value43 : Target.{u} 9 19 17 174225901101657715130016570829763113123842 174228559577932623033430299958160035415026 :=
  C22LongNumeric.leaf r43 (by decide) (by decide) (by decide) ready43 (by decide +kernel) (by decide +kernel)
private abbrev r44 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache3 Erdos556External.TeamC28Long9.r152
private theorem ready44 : r44.valid (C28ChordBounds.chord 174225901101657715125294204346893467910150)=true :=
  C22Long9Cache1Imported% C28Long9Cache3 Erdos556External.TeamC28Long9.ready152
theorem value44 : Target.{u} 9 19 17 174225901101657715125294204346893467910150 174228559577932623033430299958160035415030 :=
  C22LongNumeric.leaf r44 (by decide) (by decide) (by decide) ready44 (by decide +kernel) (by decide +kernel)
private abbrev r45 : Rule 9 :=
  C22Long9Cache1Imported% C26Long9Cache4 Erdos556External.TeamC26Long9.r178
private theorem ready45 : r45.valid (C28ChordBounds.chord 174225901142222534332597545194787970482178)=true :=
  C22Long9Cache1Imported% C26Long9Cache4 Erdos556External.TeamC26Long9.ready178
theorem value45 : Target.{u} 9 19 17 174225901142222534332597545194787970482178 174228559618497442240733640806054537987062 :=
  C22LongNumeric.leaf r45 (by decide) (by decide) (by decide) ready45 (by decide +kernel) (by decide +kernel)
private abbrev r46 : Rule 9 :=
  C22Long9Cache1Imported% C26Long9Cache15 Erdos556External.TeamC26Long9.r676
private theorem ready46 : r46.valid (C28ChordBounds.chord 174225901101657715125294204347168345817090)=true :=
  C22Long9Cache1Imported% C26Long9Cache15 Erdos556External.TeamC26Long9.ready676
theorem value46 : Target.{u} 9 19 17 174225901101657715125294204347168345817090 174228559618497442240733640806329415894006 :=
  C22LongNumeric.leaf r46 (by decide) (by decide) (by decide) ready46 (by decide +kernel) (by decide +kernel)
private abbrev r47 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r44
private theorem ready47 : r47.valid (C28ChordBounds.chord 174225901101657560382789293674359104471050)=true :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready44
theorem value47 : Target.{u} 9 19 17 174225901101657560382789293674359104471050 174228559577932623032249708335999504614398 :=
  C22LongNumeric.leaf r47 (by decide) (by decide) (by decide) ready47 (by decide +kernel) (by decide +kernel)
private abbrev r48 : Rule 9 :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.r142
private theorem ready48 : r48.valid (C28ChordBounds.chord 174225901101657560382789293674359112859658)=true :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.ready142
theorem value48 : Target.{u} 9 19 17 174225901101657560382789293674359112859658 174228559577932623032249708335999513003006 :=
  C22LongNumeric.leaf r48 (by decide) (by decide) (by decide) ready48 (by decide +kernel) (by decide +kernel)
private abbrev r49 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r54
private theorem ready49 : r49.valid (C28ChordBounds.chord 174225901101657560382789293675458616098826)=true :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready54
theorem value49 : Target.{u} 9 19 17 174225901101657560382789293675458616098826 174228559577932623032249708337099024630782 :=
  C22LongNumeric.leaf r49 (by decide) (by decide) (by decide) ready49 (by decide +kernel) (by decide +kernel)
private abbrev r50 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r49
private theorem ready50 : r50.valid (C28ChordBounds.chord 174225901142222379590092634522253607043082)=true :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready49
theorem value50 : Target.{u} 9 19 17 174225901142222379590092634522253607043082 174228559618497442239553049184993518814206 :=
  C22LongNumeric.leaf r50 (by decide) (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
private abbrev r51 : Rule 9 :=
  C22Long9Cache1Imported% C26Long9Cache1 Erdos556External.TeamC26Long9.r78
private theorem ready51 : r51.valid (C28ChordBounds.chord 174225901142222379590092634522253615431690)=true :=
  C22Long9Cache1Imported% C26Long9Cache1 Erdos556External.TeamC26Long9.ready78
theorem value51 : Target.{u} 9 19 17 174225901142222379590092634522253615431690 174228559618497442239553049184993527202814 :=
  C22LongNumeric.leaf r51 (by decide) (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
private abbrev r52 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.r51
private theorem ready52 : r52.valid (C28ChordBounds.chord 174225901101657560382789293674908860284938)=true :=
  C22Long9Cache1Imported% C28Long9Cache1 Erdos556External.TeamC28Long9.ready51
theorem value52 : Target.{u} 9 19 17 174225901101657560382789293674908860284938 174228559598215032635901378761596014953470 :=
  C22LongNumeric.leaf r52 (by decide) (by decide) (by decide) ready52 (by decide +kernel) (by decide +kernel)
private def r53 : Rule 9 := ⟨2,654820258320,8,2557821729,1,9,[⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(1,5),10473046301200⟩,⟨(1,7),10472542861840⟩,⟨(1,8),10488619881520⟩,⟨(1,9),10587757499440⟩,⟨(2,3),10477124166160⟩,⟨(3,4),10477124596240⟩,⟨(3,7),10472543384080⟩,⟨(3,8),10489188217360⟩,⟨(3,9),10596848792080⟩,⟨(4,5),10477130494480⟩,⟨(5,7),10473182605840⟩,⟨(7,8),10490295366160⟩,⟨(7,9),10615117853200⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(2,4),654820258320,2,4⟩,⟨(2,5),654820258320,2,5⟩],[⟨(2,4),(2,5),1,10477131441200⟩]⟩]⟩
private theorem ready53 : r53.valid (C28ChordBounds.chord 174225901121939969986440964098856111570954)=true :=
  C28LongCover.complete r53 (C28ChordBounds.chord 174225901121939969986440964098856111570954) (by decide +kernel) (C28LongCover.check_sound r53 (by decide +kernel))
theorem value53 : Target.{u} 9 19 17 174225901121939969986440964098856111570954 174228559618497442239553049185543266239486 :=
  C22LongNumeric.leaf r53 (by decide) (by decide) (by decide) ready53 (by decide +kernel) (by decide +kernel)
private def r54 : Rule 9 := ⟨2,654820258320,10,654820258320,0,9,[⟨(0,1),10477124133280⟩,⟨(0,3),10450316379040⟩,⟨(0,7),10450247182240⟩,⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(1,6),10476016986640⟩,⟨(1,8),10488619881520⟩,⟨(2,3),10477124166160⟩,⟨(2,7),10450367829040⟩,⟨(2,9),10592267434000⟩,⟨(3,4),10477124596240⟩,⟨(3,8),10489188217360⟩,⟨(4,5),10477130494480⟩,⟨(4,9),10601429996080⟩,⟨(5,6),10477209137680⟩,⟨(6,7),10478215770640⟩,⟨(6,9),10609981814800⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(0,4),653144773680,0,2⟩,⟨(3,5),654820258320,3,5⟩],[⟨(0,4),(3,5),2,167205062522016⟩]⟩,⟨[⟨(0,5),653144773680,0,3⟩,⟨(1,7),653144773680,5,7⟩,⟨(2,6),653144773680,4,6⟩],[⟨(0,5),(1,7),1,10478397113760⟩,⟨(0,5),(2,6),1,10477222708640⟩,⟨(1,7),(2,6),2,167650067371056⟩]⟩,⟨[⟨(1,9),653144773680,7,9⟩,⟨(2,8),653144773680,6,8⟩],[⟨(1,9),(2,8),2,169430863991856⟩]⟩,⟨[⟨(6,8),654820258320,6,8⟩,⟨(7,9),654820258320,7,9⟩],[⟨(6,8),(7,9),2,170942488916496⟩]⟩]⟩
private theorem ready54 : r54.valid (C28ChordBounds.chord 174225901101657560382789293674908877062154)=true :=
  C28LongCover.complete r54 (C28ChordBounds.chord 174225901101657560382789293674908877062154) (by decide +kernel) (C28LongCover.check_sound r54 (by decide +kernel))
theorem value54 : Target.{u} 9 19 17 174225901101657560382789293674908877062154 174228559618497442239553049185543283016702 :=
  C22LongNumeric.leaf r54 (by decide) (by decide) (by decide) ready54 (by decide +kernel) (by decide +kernel)
private abbrev r55 : Rule 9 :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.r147
private theorem ready55 : r55.valid (C28ChordBounds.chord 174225901101657560383969885295076515774474)=true :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.ready147
theorem value55 : Target.{u} 9 19 17 174225901101657560383969885295076515774474 174225901162505717666482922519605771240446 :=
  C22LongNumeric.leaf r55 (by decide) (by decide) (by decide) ready55 (by decide +kernel) (by decide +kernel)
private def r56 : Rule 9 := ⟨2,654820258320,8,2271560481,1,8,[⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(1,5),10477108859440⟩,⟨(2,3),10477124166160⟩,⟨(3,4),10477124596240⟩,⟨(3,5),10477108867600⟩,⟨(4,5),10477130494480⟩,⟨(5,6),10477209137680⟩,⟨(5,7),10478200042000⟩,⟨(5,8),10413775532560⟩,⟨(6,7),10478215770640⟩,⟨(6,8),10413791261200⟩,⟨(7,8),10490295366160⟩],[⟨[⟨(1,3),654820258320,1,3⟩,⟨(2,4),654820258320,2,4⟩],[⟨(1,3),(2,4),2,167633994529296⟩]⟩]⟩
private theorem ready56 : r56.valid (C28ChordBounds.chord 174228559557649130215715692909197076463626)=true :=
  C28LongCover.complete r56 (C28ChordBounds.chord 174228559557649130215715692909197076463626) (by decide +kernel) (C28LongCover.check_sound r56 (by decide +kernel))
theorem value56 : Target.{u} 9 19 17 174228559557649130215715692909197076463626 174228559618497287498228730133726331929598 :=
  C22LongNumeric.leaf r56 (by decide) (by decide) (by decide) ready56 (by decide +kernel) (by decide +kernel)
private abbrev r57 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache6 Erdos556External.TeamC28Long9.r287
private theorem ready57 : r57.valid (C28ChordBounds.chord 174225901101657715126474795967610878165002)=true :=
  C22Long9Cache1Imported% C28Long9Cache6 Erdos556External.TeamC28Long9.ready287
theorem value57 : Target.{u} 9 19 17 174225901101657715126474795967610878165002 174228559618497442240733640806260694320126 :=
  C22LongNumeric.leaf r57 (by decide) (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
private abbrev r58 : Rule 9 :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.r159
private theorem ready58 : r58.valid (C28ChordBounds.chord 174225901101657560382789293674359106568202)=true :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.ready159
theorem value58 : Target.{u} 9 19 17 174225901101657560382789293674359106568202 174228559618497442237191865944108445729786 :=
  C22LongNumeric.leaf r58 (by decide) (by decide) (by decide) ready58 (by decide +kernel) (by decide +kernel)
private def r59 : Rule 9 := ⟨2,654820258320,9,40926196240,0,9,[⟨(0,1),10477124133280⟩,⟨(0,4),10477120926880⟩,⟨(0,7),10450247182240⟩,⟨(1,2),10477124135440⟩,⟨(1,4),10477124588080⟩,⟨(2,3),10477124166160⟩,⟨(2,4),10477120955440⟩,⟨(2,6),10477205931280⟩,⟨(2,7),10450367829040⟩,⟨(2,9),10592267434000⟩,⟨(3,4),10477124596240⟩,⟨(4,6),10477208146480⟩,⟨(4,9),10601429996080⟩,⟨(6,7),10478215770640⟩,⟨(7,8),10490295366160⟩,⟨(8,9),10619144385040⟩],[⟨[⟨(0,2),654820258320,0,2⟩,⟨(1,3),654820258320,1,3⟩],[⟨(0,2),(1,3),2,167633986720416⟩]⟩,⟨[⟨(0,3),654820258320,0,3⟩,⟨(6,9),654820258320,6,9⟩],[⟨(0,3),(6,9),1,10679303357344⟩]⟩,⟨[⟨(6,8),654820258320,6,8⟩,⟨(7,9),654820258320,7,9⟩],[⟨(6,8),(7,9),2,170942488916496⟩]⟩]⟩
private theorem ready59 : r59.valid (C28ChordBounds.chord 174225901101657560382789293674359123345418)=true :=
  C28LongCover.complete r59 (C28ChordBounds.chord 174225901101657560382789293674359123345418) (by decide +kernel) (C28LongCover.check_sound r59 (by decide +kernel))
theorem value59 : Target.{u} 9 19 17 174225901101657560382789293674359123345418 174228559618497442237191865944108462507002 :=
  C22LongNumeric.leaf r59 (by decide) (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
private abbrev r60 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.r554
private theorem ready60 : r60.valid (C28ChordBounds.chord 174225901101657560385150476915793929175050)=true :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.ready554
theorem value60 : Target.{u} 9 19 17 174225901101657560385150476915793929175050 174228559618497442239553049185543285113850 :=
  C22LongNumeric.leaf r60 (by decide) (by decide) (by decide) ready60 (by decide +kernel) (by decide +kernel)
private abbrev r61 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.r550
private theorem ready61 : r61.valid (C28ChordBounds.chord 174225901101657560382789293674359106568206)=true :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.ready550
theorem value61 : Target.{u} 9 19 17 174225901101657560382789293674359106568206 174228559618497442239553049185543285113854 :=
  C22LongNumeric.leaf r61 (by decide) (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
private abbrev r62 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.r555
private theorem ready62 : r62.valid (C28ChordBounds.chord 174225901101657560383969885295076517871626)=true :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.ready555
theorem value62 : Target.{u} 9 19 17 174225901101657560383969885295076517871626 174228559618497442240733640806260696417278 :=
  C22LongNumeric.leaf r62 (by decide) (by decide) (by decide) ready62 (by decide +kernel) (by decide +kernel)
private abbrev r63 : Rule 9 :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.r172
private theorem ready63 : r63.valid (C28ChordBounds.chord 174225901101657560382789293674427823947786)=true :=
  C22Long9Cache1Imported% C24Long9Cache4 Erdos556External.TeamC24Long9.ready172
theorem value63 : Target.{u} 9 19 17 174225901101657560382789293674427823947786 174228559618497132755723801446862171145214 :=
  C22LongNumeric.leaf r63 (by decide) (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
private abbrev r64 : Rule 9 :=
  C22Long9Cache1Imported% C26Long9Cache16 Erdos556External.TeamC26Long9.r737
private theorem ready64 : r64.valid (C28ChordBounds.chord 174225901101657560382789311688826333429770)=true :=
  C22Long9Cache1Imported% C26Long9Cache16 Erdos556External.TeamC26Long9.ready737
theorem value64 : Target.{u} 9 19 17 174225901101657560382789311688826333429770 174228559618497132755723819461260680627198 :=
  C22LongNumeric.leaf r64 (by decide) (by decide) (by decide) ready64 (by decide +kernel) (by decide +kernel)
private abbrev r65 : Rule 9 :=
  C22Long9Cache1Imported% C26Long9Cache26 Erdos556External.TeamC26Long9.r1199
private theorem ready65 : r65.valid (C28ChordBounds.chord 174225901101657869867799115019496548728842)=true :=
  C22Long9Cache1Imported% C26Long9Cache26 Erdos556External.TeamC26Long9.ready1199
theorem value65 : Target.{u} 9 19 17 174225901101657869867799115019496548728842 174228559618497442240733640806329405408254 :=
  C22LongNumeric.leaf r65 (by decide) (by decide) (by decide) ready65 (by decide +kernel) (by decide +kernel)
private abbrev r66 : Rule 9 :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.r556
private theorem ready66 : r66.valid (C28ChordBounds.chord 174225901101657560382789293674427826044938)=true :=
  C22Long9Cache1Imported% C28Long9Cache12 Erdos556External.TeamC28Long9.ready556
theorem value66 : Target.{u} 9 19 17 174225901101657560382789293674427826044938 174228559618497442240733640806329407505406 :=
  C22LongNumeric.leaf r66 (by decide) (by decide) (by decide) ready66 (by decide +kernel) (by decide +kernel)
private abbrev r67 : Rule 9 :=
  C22Long9Cache1Imported% C24Long9Cache5 Erdos556External.TeamC24Long9.r180
private theorem ready67 : r67.valid (C28ChordBounds.chord 174225901101657560382789293674427832336394)=true :=
  C22Long9Cache1Imported% C24Long9Cache5 Erdos556External.TeamC24Long9.ready180
theorem value67 : Target.{u} 9 19 17 174225901101657560382789293674427832336394 174228559618497442240733640806329415894014 :=
  C22LongNumeric.leaf r67 (by decide) (by decide) (by decide) ready67 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC22Long9
