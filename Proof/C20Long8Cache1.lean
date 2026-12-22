module
public meta import Lean.PrivateName
import all C24Long8Cache12
import all C24Long8Cache4
import all C24Long8Cache6
import all C24Long8Cache7
import all C26Long8Cache3
import all C26Long8Cache5
import all C26Long8Cache6
import all C28Long8Cache1
import all C28Long8Cache2
import all C28Long8Cache3
import all C28Long8Cache5
import all C28Long8Cache8
import all C28Long8Cache9
import all C20LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC20Long8
open C28LongRuleData C20LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C20Long8Cache1Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private def r38 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,2),581486056080⟩,⟨(0,4),581516276880⟩,⟨(1,2),581519485200⟩,⟨(2,3),581519512080⟩,⟨(2,4),581484234000⟩,⟨(2,5),581486088720⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(1,4),36344967696,1,4⟩],[⟨(0,3),(1,4),2,9304319009680⟩]⟩,⟨[⟨(1,3),36344967696,1,3⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(5,8),36344967696,5,8⟩],[⟨(5,7),(5,8),1,594206405136⟩]⟩,⟨[⟨(6,8),36344967696,6,8⟩],[]⟩]⟩
private theorem ready38 : r38.valid (C28ChordBounds.chord 1329238137067089541512683692291784706)=true :=
  C28LongCover.complete r38 (C28ChordBounds.chord 1329238137067089541512683692291784706) (by decide +kernel) (C28LongCover.check_sound r38 (by decide +kernel))
theorem value38 : Target.{u} 8 17 13 1329238137067089541512683692291784706 1329238137376582815592469297374167538 :=
  C20LongNumeric.leaf r38 (by decide) (by decide) (by decide) ready38 (by decide +kernel) (by decide +kernel)
private def r39 : Rule 8 := ⟨2,36344967696,8,1985229328,0,7,[⟨(0,1),581519483280⟩,⟨(0,2),581486056080⟩,⟨(0,4),581516276880⟩,⟨(1,2),581519485200⟩,⟨(2,3),581519512080⟩,⟨(2,4),581484234000⟩,⟨(2,5),581486088720⟩,⟨(2,6),581584504080⟩,⟨(2,7),577557972240⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(0,3),36344967696,0,3⟩,⟨(4,6),36344967696,4,6⟩],[⟨(0,3),(4,6),2,9305655944080⟩]⟩,⟨[⟨(1,3),36344967696,1,3⟩],[]⟩]⟩
private theorem ready39 : r39.valid (C28ChordBounds.chord 1329258419476693193183107639543070722)=true :=
  C28LongCover.complete r39 (C28ChordBounds.chord 1329258419476693193183107639543070722) (by decide +kernel) (C28LongCover.check_sound r39 (by decide +kernel))
theorem value39 : Target.{u} 8 17 13 1329258419476693193183107639543070722 1329258419786186467262893244625453554 :=
  C20LongNumeric.leaf r39 (by decide) (by decide) (by decide) ready39 (by decide +kernel) (by decide +kernel)
private abbrev r40 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r101
private theorem ready40 : r40.valid (C28ChordBounds.chord 1329238137067089541512683692298076162)=true :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready101
theorem value40 : Target.{u} 8 17 13 1329238137067089541512683692298076162 1329258419786181744896410374988628434 :=
  C20LongNumeric.leaf r40 (by decide) (by decide) (by decide) ready40 (by decide +kernel) (by decide +kernel)
private def r41 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,4),580126135440⟩,⟨(0,6),580126004880⟩,⟨(1,2),581519485200⟩,⟨(1,4),581483730000⟩,⟨(1,6),581583385680⟩,⟨(2,3),581519512080⟩,⟨(2,4),580132288080⟩,⟨(2,5),581486088720⟩,⟨(2,6),580132418640⟩,⟨(2,8),589002270480⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩,⟨(4,6),580126151760⟩,⟨(4,7),582309261840⟩,⟨(4,8),589536786000⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(6,8),590139765840⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩,⟨(5,8),36344967696,5,8⟩],[⟨(0,3),(5,8),1,594155742096⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready41 : r41.valid (C28ChordBounds.chord 1329238137067089541512683692298076194)=true :=
  C28LongCover.complete r41 (C28ChordBounds.chord 1329238137067089541512683692298076194) (by decide +kernel) (C28LongCover.check_sound r41 (by decide +kernel))
theorem value41 : Target.{u} 8 17 13 1329238137067089541512683692298076194 1329258419786181744896410374988628466 :=
  C20LongNumeric.leaf r41 (by decide) (by decide) (by decide) ready41 (by decide +kernel) (by decide +kernel)
private abbrev r42 : Rule 8 :=
  C20Long8Cache1Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r187
private theorem ready42 : r42.valid (C28ChordBounds.chord 1329238137067094263879166561943289858)=true :=
  C20Long8Cache1Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready187
theorem value42 : Target.{u} 8 17 13 1329238137067094263879166561943289858 1329258419786186467262893244633842162 :=
  C20LongNumeric.leaf r42 (by decide) (by decide) (by decide) ready42 (by decide +kernel) (by decide +kernel)
private abbrev r43 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r105
private theorem ready43 : r43.valid (C28ChordBounds.chord 1329238137221832046423356226652078082)=true :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready105
theorem value43 : Target.{u} 8 17 13 1329238137221832046423356226652078082 1329258419940924249807082909351018994 :=
  C20LongNumeric.leaf r43 (by decide) (by decide) (by decide) ready43 (by decide +kernel) (by decide +kernel)
private abbrev r44 : Rule 8 :=
  C20Long8Cache1Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.r188
private theorem ready44 : r44.valid (C28ChordBounds.chord 1329238137221836768789839096297291778)=true :=
  C20Long8Cache1Imported% C26Long8Cache3 Erdos556External.TeamC26Long8.ready188
theorem value44 : Target.{u} 8 17 13 1329238137221836768789839096297291778 1329258419940928972173565778996232690 :=
  C20LongNumeric.leaf r44 (by decide) (by decide) (by decide) ready44 (by decide +kernel) (by decide +kernel)
private abbrev r45 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r108
private theorem ready45 : r45.valid (C28ChordBounds.chord 1329238137067089541512683692289687558)=true :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready108
theorem value45 : Target.{u} 8 17 13 1329238137067089541512683692289687558 1329258419940928972173565778994135542 :=
  C20LongNumeric.leaf r45 (by decide) (by decide) (by decide) ready45 (by decide +kernel) (by decide +kernel)
private abbrev r46 : Rule 8 :=
  C20Long8Cache1Imported% C24Long8Cache12 Erdos556External.TeamC24Long8.r518
private theorem ready46 : r46.valid (C28ChordBounds.chord 1329238137067089541512683692291784710)=true :=
  C20Long8Cache1Imported% C24Long8Cache12 Erdos556External.TeamC24Long8.ready518
theorem value46 : Target.{u} 8 17 13 1329238137067089541512683692291784710 1329258419940928972173565778996232694 :=
  C20LongNumeric.leaf r46 (by decide) (by decide) (by decide) ready46 (by decide +kernel) (by decide +kernel)
private abbrev r47 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r103
private theorem ready47 : r47.valid (C28ChordBounds.chord 1329238137067089541512683761009164290)=true :=
  C20Long8Cache1Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready103
theorem value47 : Target.{u} 8 17 13 1329238137067089541512683761009164290 1329258419940928972173565847713087990 :=
  C20LongNumeric.leaf r47 (by decide) (by decide) (by decide) ready47 (by decide +kernel) (by decide +kernel)
private def r48 : Rule 8 := ⟨1,36344967696,5,340496,0,5,[⟨(0,1),581519483280⟩,⟨(0,2),581519479440⟩,⟨(0,3),581519414160⟩,⟨(0,5),581482726800⟩,⟨(1,2),581519485200⟩,⟨(1,3),581519423760⟩,⟨(1,5),581483911440⟩,⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(3,5),581524734480⟩],[]⟩
private theorem ready48 : r48.valid (C28ChordBounds.chord 1329238137067089541512683761009688578)=true :=
  C28LongCover.complete r48 (C28ChordBounds.chord 1329238137067089541512683761009688578) (by decide +kernel) (C28LongCover.check_sound r48 (by decide +kernel))
theorem value48 : Target.{u} 8 17 13 1329238137067089541512683761009688578 1329258419940928972173565847713612278 :=
  C20LongNumeric.leaf r48 (by decide) (by decide) (by decide) ready48 (by decide +kernel) (by decide +kernel)
private def r49 : Rule 8 := ⟨1,36344967696,6,5517840,0,5,[⟨(0,1),581519483280⟩,⟨(0,2),581486056080⟩,⟨(0,3),581516280720⟩,⟨(0,4),581516276880⟩,⟨(0,5),581485860240⟩,⟨(1,2),581519485200⟩,⟨(1,3),581519423760⟩,⟨(1,5),581483911440⟩,⟨(2,3),581519512080⟩,⟨(2,4),581484234000⟩,⟨(2,5),581486088720⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(4,5),581524795920⟩],[⟨[⟨(1,4),36344967696,1,4⟩],[]⟩]⟩
private theorem ready49 : r49.valid (C28ChordBounds.chord 1329238137067089541512683761011261442)=true :=
  C28LongCover.complete r49 (C28ChordBounds.chord 1329238137067089541512683761011261442) (by decide +kernel) (C28LongCover.check_sound r49 (by decide +kernel))
theorem value49 : Target.{u} 8 17 13 1329238137067089541512683761011261442 1329258419940928972173565847715709430 :=
  C20LongNumeric.leaf r49 (by decide) (by decide) (by decide) ready49 (by decide +kernel) (by decide +kernel)
private abbrev r50 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r111
private theorem ready50 : r50.valid (C28ChordBounds.chord 1329238137067089541494669431219159042)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready111
theorem value50 : Target.{u} 8 17 13 1329238137067089541494669431219159042 1329238137531321778692251088639492598 :=
  C20LongNumeric.leaf r50 (by decide) (by decide) (by decide) ready50 (by decide +kernel) (by decide +kernel)
private abbrev r51 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r124
private theorem ready51 : r51.valid (C28ChordBounds.chord 1329238137067091902677910866041765890)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready124
theorem value51 : Target.{u} 8 17 13 1329238137067091902677910866041765890 1329238137531324139875492523462099446 :=
  C20LongNumeric.leaf r51 (by decide) (by decide) (by decide) ready51 (by decide +kernel) (by decide +kernel)
private def r52 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(0,4),581516276880⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,5),581524795920⟩,⟨(4,6),581586593040⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(0,3),(2,4),2,9304260887440⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩,⟨[⟨(5,8),36344967696,5,8⟩],[]⟩]⟩
private theorem ready52 : r52.valid (C28ChordBounds.chord 1329238137067089541494669431221256194)=true :=
  C28LongCover.complete r52 (C28ChordBounds.chord 1329238137067089541494669431221256194) (by decide +kernel) (C28LongCover.check_sound r52 (by decide +kernel))
theorem value52 : Target.{u} 8 17 13 1329238137067089541494669431221256194 1329238137531324139875492523464196594 :=
  C20LongNumeric.leaf r52 (by decide) (by decide) (by decide) ready52 (by decide +kernel) (by decide +kernel)
private def r53 : Rule 8 := ⟨1,36344967696,5,410401,1,6,[⟨(1,2),581519485200⟩,⟨(1,3),581519511840⟩,⟨(1,4),581517396240⟩,⟨(1,6),581583586080⟩,⟨(2,3),581519512080⟩,⟨(2,6),581584504080⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,6),581586593040⟩],[⟨[⟨(2,4),36344967696,2,4⟩],[]⟩]⟩
private theorem ready53 : r53.valid (C28ChordBounds.chord 1329238137067089541494669431221256198)=true :=
  C28LongCover.complete r53 (C28ChordBounds.chord 1329238137067089541494669431221256198) (by decide +kernel) (C28LongCover.check_sound r53 (by decide +kernel))
theorem value53 : Target.{u} 8 17 13 1329238137067089541494669431221256198 1329238137531324139875492523464196598 :=
  C20LongNumeric.leaf r53 (by decide) (by decide) (by decide) ready53 (by decide +kernel) (by decide +kernel)
private def r54 : Rule 8 := ⟨2,36344967696,9,36344967696,0,8,[⟨(0,1),581519483280⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,5),581524795920⟩,⟨(4,6),580702851600⟩,⟨(4,8),589574910480⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(6,8),590142001680⟩,⟨(7,8),590395748880⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,3),36344967696,0,3⟩],[]⟩,⟨[⟨(4,7),36344967696,4,7⟩,⟨(5,8),36344967696,5,8⟩],[⟨(4,7),(5,8),2,9506500391440⟩]⟩,⟨[⟨(5,7),36344967696,5,7⟩],[]⟩]⟩
private theorem ready54 : r54.valid (C28ChordBounds.chord 1329238137067089541530698228238123010)=true :=
  C28LongCover.complete r54 (C28ChordBounds.chord 1329238137067089541530698228238123010) (by decide +kernel) (C28LongCover.check_sound r54 (by decide +kernel))
theorem value54 : Target.{u} 8 17 13 1329238137067089541530698228238123010 1329238137531324139911520220971532774 :=
  C20LongNumeric.leaf r54 (by decide) (by decide) (by decide) ready54 (by decide +kernel) (by decide +kernel)
private def r55 : Rule 8 := ⟨1,36344967696,5,410401,1,6,[⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,6),559758666000⟩,⟨(2,3),581519512080⟩,⟨(2,6),580698673680⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,6),580702851600⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩]⟩
private theorem ready55 : r55.valid (C28ChordBounds.chord 1329238137067089541530699327749750786)=true :=
  C28LongCover.complete r55 (C28ChordBounds.chord 1329238137067089541530699327749750786) (by decide +kernel) (C28LongCover.check_sound r55 (by decide +kernel))
theorem value55 : Target.{u} 8 17 13 1329238137067089541530699327749750786 1329238137531324139911521320483160550 :=
  C20LongNumeric.leaf r55 (by decide) (by decide) (by decide) ready55 (by decide +kernel) (by decide +kernel)
private abbrev r56 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache9 Erdos556External.TeamC28Long8.r364
private theorem ready56 : r56.valid (C28ChordBounds.chord 1329238137067089541530698228238123026)=true :=
  C20Long8Cache1Imported% C28Long8Cache9 Erdos556External.TeamC28Long8.ready364
theorem value56 : Target.{u} 8 17 13 1329238137067089541530698228238123026 1329238137531324139911521320483160566 :=
  C20LongNumeric.leaf r56 (by decide) (by decide) (by decide) ready56 (by decide +kernel) (by decide +kernel)
private abbrev r57 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r136
private theorem ready57 : r57.valid (C28ChordBounds.chord 1329238137067089541494669431227547650)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready136
theorem value57 : Target.{u} 8 17 13 1329238137067089541494669431227547650 1329238137221839130090175976888861158 :=
  C20LongNumeric.leaf r57 (by decide) (by decide) (by decide) ready57 (by decide +kernel) (by decide +kernel)
private abbrev r58 : Rule 8 :=
  C20Long8Cache1Imported% C26Long8Cache5 Erdos556External.TeamC26Long8.r252
private theorem ready58 : r58.valid (C28ChordBounds.chord 1329238137067089541494669706105454594)=true :=
  C20Long8Cache1Imported% C26Long8Cache5 Erdos556External.TeamC26Long8.ready252
theorem value58 : Target.{u} 8 17 13 1329238137067089541494669706105454594 1329238137221839130090176251766768102 :=
  C20LongNumeric.leaf r58 (by decide) (by decide) (by decide) ready58 (by decide +kernel) (by decide +kernel)
private abbrev r59 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r137
private theorem ready59 : r59.valid (C28ChordBounds.chord 1329238137376574551316014499952328706)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready137
theorem value59 : Target.{u} 8 17 13 1329238137376574551316014499952328706 1329238137531324139911521320491549158 :=
  C20LongNumeric.leaf r59 (by decide) (by decide) (by decide) ready59 (by decide +kernel) (by decide +kernel)
private abbrev r60 : Rule 8 :=
  C20Long8Cache1Imported% C24Long8Cache7 Erdos556External.TeamC24Long8.r339
private theorem ready60 : r60.valid (C28ChordBounds.chord 1329238137067089541494669431227547666)=true :=
  C20Long8Cache1Imported% C24Long8Cache7 Erdos556External.TeamC24Long8.ready339
theorem value60 : Target.{u} 8 17 13 1329238137067089541494669431227547666 1329238137531324139911521320491549174 :=
  C20LongNumeric.leaf r60 (by decide) (by decide) (by decide) ready60 (by decide +kernel) (by decide +kernel)
private abbrev r61 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r139
private theorem ready61 : r61.valid (C28ChordBounds.chord 1329258419476693193165093378470445058)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready139
theorem value61 : Target.{u} 8 17 13 1329258419476693193165093378470445058 1329258419940925430362675035901264374 :=
  C20LongNumeric.leaf r61 (by decide) (by decide) (by decide) ready61 (by decide +kernel) (by decide +kernel)
private def r62 : Rule 8 := ⟨1,36344967696,5,484657,1,7,[⟨(1,3),577477163280⟩,⟨(1,5),577475074320⟩,⟨(1,6),580947110160⟩,⟨(1,7),576904788240⟩,⟨(3,5),577477620240⟩,⟨(3,6),580985106960⟩,⟨(3,7),576942846480⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready62 : r62.valid (C28ChordBounds.chord 1329258419476695554348334813293051906)=true :=
  C28LongCover.complete r62 (C28ChordBounds.chord 1329258419476695554348334813293051906) (by decide +kernel) (C28LongCover.check_sound r62 (by decide +kernel))
theorem value62 : Target.{u} 8 17 13 1329258419476695554348334813293051906 1329258419940927791545916470723871222 :=
  C20LongNumeric.leaf r62 (by decide) (by decide) (by decide) ready62 (by decide +kernel) (by decide +kernel)
private abbrev r63 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.r198
private theorem ready63 : r63.valid (C28ChordBounds.chord 1329258419476693193201122175489409026)=true :=
  C20Long8Cache1Imported% C28Long8Cache5 Erdos556External.TeamC28Long8.ready198
theorem value63 : Target.{u} 8 17 13 1329258419476693193201122175489409026 1329258419940927791581945267742835190 :=
  C20LongNumeric.leaf r63 (by decide) (by decide) (by decide) ready63 (by decide +kernel) (by decide +kernel)
private abbrev r64 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r141
private theorem ready64 : r64.valid (C28ChordBounds.chord 1329238137067090722086290148630462466)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready141
theorem value64 : Target.{u} 8 17 13 1329238137067090722086290148630462466 1329258419786186467217857454518043126 :=
  C20LongNumeric.leaf r64 (by decide) (by decide) (by decide) ready64 (by decide +kernel) (by decide +kernel)
private abbrev r65 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r143
private theorem ready65 : r65.valid (C28ChordBounds.chord 1329238137221833226996962682992852994)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready143
theorem value65 : Target.{u} 8 17 13 1329238137221833226996962682992852994 1329258419940928972128529988880433654 :=
  C20LongNumeric.leaf r65 (by decide) (by decide) (by decide) ready65 (by decide +kernel) (by decide +kernel)
private abbrev r66 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r142
private theorem ready66 : r66.valid (C28ChordBounds.chord 1329238137067090722095297347885203458)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready142
theorem value66 : Target.{u} 8 17 13 1329238137067090722095297347885203458 1329258419940928972137537188135174646 :=
  C20LongNumeric.leaf r66 (by decide) (by decide) (by decide) ready66 (by decide +kernel) (by decide +kernel)
private abbrev r67 : Rule 8 :=
  C20Long8Cache1Imported% C24Long8Cache6 Erdos556External.TeamC24Long8.r279
private theorem ready67 : r67.valid (C28ChordBounds.chord 1329238137067090722122318945649426434)=true :=
  C20Long8Cache1Imported% C24Long8Cache6 Erdos556External.TeamC24Long8.ready279
theorem value67 : Target.{u} 8 17 13 1329238137067090722122318945649426434 1329258419940928972173565985154138614 :=
  C20LongNumeric.leaf r67 (by decide) (by decide) (by decide) ready67 (by decide +kernel) (by decide +kernel)
private abbrev r68 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r144
private theorem ready68 : r68.valid (C28ChordBounds.chord 1329238137067089541494669431219683330)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready144
theorem value68 : Target.{u} 8 17 13 1329238137067089541494669431219683330 1329258419940927791581945199023882726 :=
  C20LongNumeric.leaf r68 (by decide) (by decide) (by decide) ready68 (by decide +kernel) (by decide +kernel)
private abbrev r69 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r145
private theorem ready69 : r69.valid (C28ChordBounds.chord 1329238137067089541494669499939160066)=true :=
  C20Long8Cache1Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready145
theorem value69 : Target.{u} 8 17 13 1329238137067089541494669499939160066 1329258419940927791581945267743359462 :=
  C20LongNumeric.leaf r69 (by decide) (by decide) (by decide) ready69 (by decide +kernel) (by decide +kernel)
private abbrev r70 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.r331
private theorem ready70 : r70.valid (C28ChordBounds.chord 1329238137067089541494669431219683346)=true :=
  C20Long8Cache1Imported% C28Long8Cache8 Erdos556External.TeamC28Long8.ready331
theorem value70 : Target.{u} 8 17 13 1329238137067089541494669431219683346 1329258419940927791581945267743359478 :=
  C20LongNumeric.leaf r70 (by decide) (by decide) (by decide) ready70 (by decide +kernel) (by decide +kernel)
private abbrev r71 : Rule 8 :=
  C20Long8Cache1Imported% C24Long8Cache4 Erdos556External.TeamC24Long8.r187
private theorem ready71 : r71.valid (C28ChordBounds.chord 1329238137067090722086290148630986754)=true :=
  C20Long8Cache1Imported% C24Long8Cache4 Erdos556External.TeamC24Long8.ready187
theorem value71 : Target.{u} 8 17 13 1329238137067090722086290148630986754 1329258419940928972173565985154662902 :=
  C20LongNumeric.leaf r71 (by decide) (by decide) (by decide) ready71 (by decide +kernel) (by decide +kernel)
private abbrev r72 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache1 Erdos556External.TeamC28Long8.r66
private theorem ready72 : r72.valid (C28ChordBounds.chord 1329238137067089541494669293781254146)=true :=
  C20Long8Cache1Imported% C28Long8Cache1 Erdos556External.TeamC28Long8.ready66
theorem value72 : Target.{u} 8 17 13 1329238137067089541494669293781254146 1329258419786184106052628768936952306 :=
  C20LongNumeric.leaf r72 (by decide) (by decide) (by decide) ready72 (by decide +kernel) (by decide +kernel)
private abbrev r73 : Rule 8 :=
  C20Long8Cache1Imported% C28Long8Cache1 Erdos556External.TeamC28Long8.r67
private theorem ready73 : r73.valid (C28ChordBounds.chord 1329238137067089541494669843537068034)=true :=
  C20Long8Cache1Imported% C28Long8Cache1 Erdos556External.TeamC28Long8.ready67
theorem value73 : Target.{u} 8 17 13 1329238137067089541494669843537068034 1329258419786184106052629318692766194 :=
  C20LongNumeric.leaf r73 (by decide) (by decide) (by decide) ready73 (by decide +kernel) (by decide +kernel)
private abbrev r74 : Rule 8 :=
  C20Long8Cache1Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.r294
private theorem ready74 : r74.valid (C28ChordBounds.chord 1329238137067089541494669293783351298)=true :=
  C20Long8Cache1Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.ready294
theorem value74 : Target.{u} 8 17 13 1329238137067089541494669293783351298 1329258419786184106052629318694863282 :=
  C20LongNumeric.leaf r74 (by decide) (by decide) (by decide) ready74 (by decide +kernel) (by decide +kernel)
private abbrev r75 : Rule 8 :=
  C20Long8Cache1Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.r298
private theorem ready75 : r75.valid (C28ChordBounds.chord 1329238137067089541494669293783351362)=true :=
  C20Long8Cache1Imported% C26Long8Cache6 Erdos556External.TeamC26Long8.ready298
theorem value75 : Target.{u} 8 17 13 1329238137067089541494669293783351362 1329258419786184106052629318694863346 :=
  C20LongNumeric.leaf r75 (by decide) (by decide) (by decide) ready75 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC20Long8
