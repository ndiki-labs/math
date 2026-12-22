module
public meta import Lean.PrivateName
import all C28Long8Cache2
import all C28Long8Cache3
import all C26LongNumeric
import all C28LongCover

namespace Erdos556External.TeamC26Long8
open C28LongRuleData C26LongTree
universe u
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

macro "C26Long8Cache2Imported%" moduleName:ident declaration:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore moduleName.getId.eraseMacroScopes
    declaration.getId.eraseMacroScopes))

private theorem qRoof : 8≤9 := by decide

private abbrev r101 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r98
private theorem ready101 : r101.valid (C28ChordBounds.chord 1329238137067091902695925127112294402)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready98
theorem value101 : Target.{u} 8 1329238137067091902695925127112294402 1329258419476696735039036234357014954 :=
  C26LongNumeric.leaf r101 (by decide) (by decide) ready101 (by decide +kernel) (by decide +kernel)
private def r103 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(2,7),572896285200⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩,⟨[⟨(2,6),36311544336,2,4⟩,⟨(3,7),35810193936,3,5⟩],[⟨(2,6),(3,7),2,9158920671760⟩]⟩,⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready103 : r103.valid (C28ChordBounds.chord 1329238137376576912517270195837075458)=true :=
  C28LongCover.complete r103 (C28ChordBounds.chord 1329238137376576912517270195837075458) (by decide +kernel) (C28LongCover.check_sound r103 (by decide +kernel))
theorem value103 : Target.{u} 8 1329238137376576912517270195837075458 1329258419786181744860381303082320298 :=
  C26LongNumeric.leaf r103 (by decide) (by decide) ready103 (by decide +kernel) (by decide +kernel)
private def r104 : Rule 8 := ⟨1,36344967696,6,6636321,1,6,[⟨(1,2),581519485200⟩,⟨(1,5),580987724640⟩,⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(3,4),581519880720⟩,⟨(3,6),580985106960⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,4),36344967696,1,4⟩,⟨(2,6),36311544336,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(1,4),(2,6),1,581601282320⟩,⟨(1,4),(3,5),2,9296744260960⟩,⟨(2,6),(3,5),2,9295822754320⟩]⟩,⟨[⟨(1,6),36311544336,1,4⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready104 : r104.valid (C28ChordBounds.chord 1329238137067091902695925127112294466)=true :=
  C28LongCover.complete r104 (C28ChordBounds.chord 1329238137067091902695925127112294466) (by decide +kernel) (C28LongCover.check_sound r104 (by decide +kernel))
theorem value104 : Target.{u} 8 1329238137067091902695925127112294466 1329258419786181744860381303082320362 :=
  C26LongNumeric.leaf r104 (by decide) (by decide) ready104 (by decide +kernel) (by decide +kernel)
theorem value185 : Target.{u} 8 1329238137067096625062407996757508162 1329258419786186467217856629875409390 :=
  C26LongNumeric.leaf r104 (by decide) (by decide) ready104 (by decide +kernel) (by decide +kernel)
private abbrev r105 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r101
private theorem ready105 : r105.valid (C28ChordBounds.chord 1329238137067089541512683692298076162)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready101
theorem value105 : Target.{u} 8 1329238137067089541512683692298076162 1329258419476696735039036234365927906 :=
  C26LongNumeric.leaf r105 (by decide) (by decide) ready105 (by decide +kernel) (by decide +kernel)
private abbrev r106 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r102
private theorem ready106 : r106.valid (C28ChordBounds.chord 1329238137067089541512683692298076170)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready102
theorem value106 : Target.{u} 8 1329238137067089541512683692298076170 1329258419476696735039036234365927914 :=
  C26LongNumeric.leaf r106 (by decide) (by decide) ready106 (by decide +kernel) (by decide +kernel)
private def r107 : Rule 8 := ⟨1,36344967696,5,484674,2,7,[⟨(2,4),572457707280⟩,⟨(2,5),581486088720⟩,⟨(2,6),572357437200⟩,⟨(2,7),572361511440⟩,⟨(4,5),581524795920⟩,⟨(4,7),572968415760⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩],[⟨[⟨(4,6),36344967696,4,6⟩,⟨(5,7),36344967696,5,7⟩],[⟨(4,6),(5,7),2,9321531585040⟩]⟩]⟩
private theorem ready107 : r107.valid (C28ChordBounds.chord 1329238137376574551334028761022857218)=true :=
  C28LongCover.complete r107 (C28ChordBounds.chord 1329238137376574551334028761022857218) (by decide +kernel) (C28LongCover.check_sound r107 (by decide +kernel))
theorem value107 : Target.{u} 8 1329238137376574551334028761022857218 1329258419786181744860381303090708970 :=
  C26LongNumeric.leaf r107 (by decide) (by decide) ready107 (by decide +kernel) (by decide +kernel)
private abbrev r108 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r105
private theorem ready108 : r108.valid (C28ChordBounds.chord 1329238137221832046423356226652078082)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready105
theorem value108 : Target.{u} 8 1329238137221832046423356226652078082 1329238137531320598100629890200764906 :=
  C26LongNumeric.leaf r108 (by decide) (by decide) ready108 (by decide +kernel) (by decide +kernel)
private abbrev r110 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r107
private theorem ready110 : r110.valid (C28ChordBounds.chord 1329258419631435698093780173903364098)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready107
theorem value110 : Target.{u} 8 1329258419631435698093780173903364098 1329258419940924249771053837453099498 :=
  C26LongNumeric.leaf r110 (by decide) (by decide) ready110 (by decide +kernel) (by decide +kernel)
private abbrev r111 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r108
private theorem ready111 : r111.valid (C28ChordBounds.chord 1329238137067089541512683692289687558)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready108
theorem value111 : Target.{u} 8 1329238137067089541512683692289687558 1329258419940924249771053837452050926 :=
  C26LongNumeric.leaf r111 (by decide) (by decide) ready111 (by decide +kernel) (by decide +kernel)
theorem value140 : Target.{u} 8 1329238137067089541512683829728641030 1329238137376574551415095341034504686 :=
  C26LongNumeric.leaf r111 (by decide) (by decide) ready111 (by decide +kernel) (by decide +kernel)
private abbrev r112 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r110
private theorem ready112 : r112.valid (C28ChordBounds.chord 1329238137067089541512683692290736134)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready110
theorem value112 : Target.{u} 8 1329238137067089541512683692290736134 1329258419940924249771053837453099502 :=
  C26LongNumeric.leaf r112 (by decide) (by decide) ready112 (by decide +kernel) (by decide +kernel)
private abbrev r113 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.r103
private theorem ready113 : r113.valid (C28ChordBounds.chord 1329238137067089541512683761009164290)=true :=
  C26Long8Cache2Imported% C28Long8Cache2 Erdos556External.TeamC28Long8.ready103
theorem value113 : Target.{u} 8 1329238137067089541512683761009164290 1329258419940924249762046706917310958 :=
  C26LongNumeric.leaf r113 (by decide) (by decide) ready113 (by decide +kernel) (by decide +kernel)
theorem value142 : Target.{u} 8 1329238137067089541512683898448117762 1329238137376574551415095409755029998 :=
  C26LongNumeric.leaf r113 (by decide) (by decide) ready113 (by decide +kernel) (by decide +kernel)
theorem value263 : Target.{u} 8 1329238137067089541512684035887071234 1329258419786186467145799860470677966 :=
  C26LongNumeric.leaf r113 (by decide) (by decide) ready113 (by decide +kernel) (by decide +kernel)
theorem value393 : Target.{u} 8 1329238137067089541512683761009164306 1329258419940928972056472257401455102 :=
  C26LongNumeric.leaf r113 (by decide) (by decide) ready113 (by decide +kernel) (by decide +kernel)
private def r114 : Rule 8 := ⟨1,36344967696,5,344865,1,5,[⟨(1,2),581519485200⟩,⟨(1,3),581519423760⟩,⟨(1,4),581518379280⟩,⟨(1,5),581483911440⟩,⟨(2,3),581519512080⟩,⟨(2,4),581518529040⟩,⟨(2,5),581486088720⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(4,5),581524795920⟩],[]⟩
private theorem ready114 : r114.valid (C28ChordBounds.chord 1329238137067089541521690960263905282)=true :=
  C28LongCover.complete r114 (C28ChordBounds.chord 1329238137067089541521690960263905282) (by decide +kernel) (C28LongCover.check_sound r114 (by decide +kernel))
theorem value114 : Target.{u} 8 1329238137067089541521690960263905282 1329258419940924249771053906172051950 :=
  C26LongNumeric.leaf r114 (by decide) (by decide) ready114 (by decide +kernel) (by decide +kernel)
theorem value265 : Target.{u} 8 1329238137067089541521691235141812226 1329258419786186467154807059733807566 :=
  C26LongNumeric.leaf r114 (by decide) (by decide) ready114 (by decide +kernel) (by decide +kernel)
private def r115 : Rule 8 := ⟨1,36344967696,6,7754802,2,7,[⟨(2,3),581519512080⟩,⟨(2,4),581519876880⟩,⟨(2,5),581486088720⟩,⟨(2,7),582274605840⟩,⟨(3,4),581519880720⟩,⟨(3,5),581524734480⟩,⟨(3,7),582293471760⟩,⟨(4,5),581524795920⟩,⟨(4,7),582309261840⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326895120⟩,⟨(6,7),582342685200⟩],[⟨[⟨(2,6),36344963856,3,6⟩],[]⟩,⟨[⟨(3,6),36344967696,3,6⟩],[]⟩,⟨[⟨(4,6),36344967696,4,6⟩],[]⟩]⟩
private theorem ready115 : r115.valid (C28ChordBounds.chord 1329238137067089541512683761009688578)=true :=
  C28LongCover.complete r115 (C28ChordBounds.chord 1329238137067089541512683761009688578) (by decide +kernel) (C28LongCover.check_sound r115 (by decide +kernel))
theorem value115 : Target.{u} 8 1329238137067089541512683761009688578 1329258419940924249771053906172576238 :=
  C26LongNumeric.leaf r115 (by decide) (by decide) ready115 (by decide +kernel) (by decide +kernel)
private abbrev r116 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r111
private theorem ready116 : r116.valid (C28ChordBounds.chord 1329238137067089541494669431219159042)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready111
theorem value116 : Target.{u} 8 1329238137067089541494669431219159042 1329238137221832046486407377366286830 :=
  C26LongNumeric.leaf r116 (by decide) (by decide) ready116 (by decide +kernel) (by decide +kernel)
theorem value117 : Target.{u} 8 1329238137376574551316014499943940098 1329238137531317056307752377371591150 :=
  C26LongNumeric.leaf r116 (by decide) (by decide) ready116 (by decide +kernel) (by decide +kernel)
theorem value119 : Target.{u} 8 1329238137067089541494670530730786818 1329238137221832046486407927122100718 :=
  C26LongNumeric.leaf r116 (by decide) (by decide) ready116 (by decide +kernel) (by decide +kernel)
theorem value120 : Target.{u} 8 1329238137067089541494671080486600706 1329238137221832046477401277623173614 :=
  C26LongNumeric.leaf r116 (by decide) (by decide) ready116 (by decide +kernel) (by decide +kernel)
theorem value122 : Target.{u} 8 1329238137376574551316015599455567874 1329238137531317056298746277628477934 :=
  C26LongNumeric.leaf r116 (by decide) (by decide) ready116 (by decide +kernel) (by decide +kernel)
theorem value123 : Target.{u} 8 1329238137376574551325022798710308866 1329238137531317056307752927127405038 :=
  C26LongNumeric.leaf r116 (by decide) (by decide) ready116 (by decide +kernel) (by decide +kernel)
private abbrev r126 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r121
private theorem ready126 : r126.valid (C28ChordBounds.chord 1329238137067089541494669431223353346)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready121
theorem value126 : Target.{u} 8 1329238137067089541494669431223353346 1329238137531317056307753545606889930 :=
  C26LongNumeric.leaf r126 (by decide) (by decide) ready126 (by decide +kernel) (by decide +kernel)
private abbrev r127 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r122
private theorem ready127 : r127.valid (C28ChordBounds.chord 1329238137067089541494669431223353378)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready122
theorem value127 : Target.{u} 8 1329238137067089541494669431223353378 1329238137531317056307753545606889962 :=
  C26LongNumeric.leaf r127 (by decide) (by decide) ready127 (by decide +kernel) (by decide +kernel)
private abbrev r129 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r124
private theorem ready129 : r129.valid (C28ChordBounds.chord 1329238137067091902677910866041765890)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready124
theorem value129 : Target.{u} 8 1329238137067091902677910866041765890 1329238137531319417481986681663127982 :=
  C26LongNumeric.leaf r129 (by decide) (by decide) ready129 (by decide +kernel) (by decide +kernel)
private abbrev r132 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r127
private theorem ready132 : r132.valid (C28ChordBounds.chord 1329238137067091902677911965553393666)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready127
theorem value132 : Target.{u} 8 1329238137067091902677911965553393666 1329238137531319417490994980429496814 :=
  C26LongNumeric.leaf r132 (by decide) (by decide) ready132 (by decide +kernel) (by decide +kernel)
private abbrev r133 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r132
private theorem ready133 : r133.valid (C28ChordBounds.chord 1329238137067089541494669431220207618)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready132
theorem value133 : Target.{u} 8 1329238137067089541494669431220207618 1329238137376576912580322446068154850 :=
  C26LongNumeric.leaf r133 (by decide) (by decide) ready133 (by decide +kernel) (by decide +kernel)
private abbrev r135 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r134
private theorem ready135 : r135.valid (C28ChordBounds.chord 1329238137067089541494669431220207622)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready134
theorem value135 : Target.{u} 8 1329238137067089541494669431220207622 1329238137531319417490994980430545382 :=
  C26LongNumeric.leaf r135 (by decide) (by decide) ready135 (by decide +kernel) (by decide +kernel)
private abbrev r136 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r135
private theorem ready136 : r136.valid (C28ChordBounds.chord 1329238137067089541494669431220207626)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready135
theorem value136 : Target.{u} 8 1329238137067089541494669431220207626 1329238137531319417490994980430545390 :=
  C26LongNumeric.leaf r136 (by decide) (by decide) ready136 (by decide +kernel) (by decide +kernel)
private def r137 : Rule 8 := ⟨1,36344967696,5,344865,1,5,[⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩],[⟨(1,3),(2,4),2,9304319080720⟩]⟩,⟨[⟨(1,5),36342878736,1,3⟩],[]⟩,⟨[⟨(3,5),36344967696,3,5⟩],[]⟩]⟩
private theorem ready137 : r137.valid (C28ChordBounds.chord 1329238137067089541512683829728641026)=true :=
  C28LongCover.complete r137 (C28ChordBounds.chord 1329238137067089541512683829728641026) (by decide +kernel) (C28LongCover.check_sound r137 (by decide +kernel))
theorem value137 : Target.{u} 8 1329238137067089541512683829728641026 1329238137376574551415095341034504674 :=
  C26LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
theorem value138 : Target.{u} 8 1329238137067089541512683829728641034 1329238137376574551415094241522876906 :=
  C26LongNumeric.leaf r137 (by decide) (by decide) ready137 (by decide +kernel) (by decide +kernel)
private def r139 : Rule 8 := ⟨1,36344967696,5,484401,1,7,[⟨(1,4),581517396240⟩,⟨(1,6),581583393840⟩,⟨(1,7),559758604560⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,7),582309261840⟩,⟨(6,7),582342685200⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(3,7),36342878736,5,7⟩,⟨(4,6),36344967696,4,6⟩],[⟨(1,3),(3,7),1,559796599056⟩,⟨(1,3),(4,6),2,9305656015120⟩,⟨(3,7),(4,6),2,9316700803600⟩]⟩]⟩
private theorem ready139 : r139.valid (C28ChordBounds.chord 1329238137067089541512684929240268810)=true :=
  C28LongCover.complete r139 (C28ChordBounds.chord 1329238137067089541512684929240268810) (by decide +kernel) (C28LongCover.check_sound r139 (by decide +kernel))
theorem value139 : Target.{u} 8 1329238137067089541512684929240268810 1329238137376574551415095341034504682 :=
  C26LongNumeric.leaf r139 (by decide) (by decide) ready139 (by decide +kernel) (by decide +kernel)
private def r141 : Rule 8 := ⟨1,36344967696,6,5517840,0,5,[⟨(0,1),581519483280⟩,⟨(0,3),581519352720⟩,⟨(0,5),581485798800⟩,⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(2,3),581519512080⟩,⟨(2,5),581486088720⟩,⟨(3,4),581519880720⟩,⟨(4,5),581524795920⟩],[⟨[⟨(0,2),36344967696,0,2⟩,⟨(1,3),36344967696,1,3⟩],[⟨(0,2),(1,3),2,9304312255120⟩]⟩,⟨[⟨(0,4),36344837136,0,2⟩,⟨(1,5),36342878736,1,3⟩],[⟨(0,4),(1,5),2,9303743927440⟩]⟩,⟨[⟨(2,4),36344967696,2,4⟩,⟨(3,5),36344967696,3,5⟩],[⟨(2,4),(3,5),2,9304412557840⟩]⟩]⟩
private theorem ready141 : r141.valid (C28ChordBounds.chord 1329238137067089541512683829729689602)=true :=
  C28LongCover.complete r141 (C28ChordBounds.chord 1329238137067089541512683829729689602) (by decide +kernel) (C28LongCover.check_sound r141 (by decide +kernel))
theorem value141 : Target.{u} 8 1329238137067089541512683829729689602 1329238137376574551415095341035553262 :=
  C26LongNumeric.leaf r141 (by decide) (by decide) ready141 (by decide +kernel) (by decide +kernel)
private abbrev r143 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r130
private theorem ready143 : r143.valid (C28ChordBounds.chord 1329238137067091902695925264551247874)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready130
theorem value143 : Target.{u} 8 1329238137067091902695925264551247874 1329238137376576912598336844577636846 :=
  C26LongNumeric.leaf r143 (by decide) (by decide) ready143 (by decide +kernel) (by decide +kernel)
private def r144 : Rule 8 := ⟨1,36342878736,5,554580,4,8,[⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(4,6),581273137680⟩,⟨(4,7),582309261840⟩,⟨(4,8),589575893520⟩,⟨(6,7),582342685200⟩,⟨(6,8),590144090640⟩,⟨(7,8),590395748880⟩],[⟨[⟨(3,7),36342878736,5,7⟩,⟨(3,8),36342878736,5,8⟩],[⟨(3,7),(3,8),1,593669542416⟩]⟩]⟩
private theorem ready144 : r144.valid (C28ChordBounds.chord 1329238137221832046423356364091031554)=true :=
  C28LongCover.complete r144 (C28ChordBounds.chord 1329238137221832046423356364091031554) (by decide +kernel) (C28LongCover.check_sound r144 (by decide +kernel))
theorem value144 : Target.{u} 8 1329238137221832046423356364091031554 1329238137531319417509009378940027374 :=
  C26LongNumeric.leaf r144 (by decide) (by decide) ready144 (by decide +kernel) (by decide +kernel)
private abbrev r145 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r136
private theorem ready145 : r145.valid (C28ChordBounds.chord 1329238137067089541494669431227547650)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready136
theorem value145 : Target.{u} 8 1329238137067089541494669431227547650 1329238137531319417436951784910487974 :=
  C26LongNumeric.leaf r145 (by decide) (by decide) ready145 (by decide +kernel) (by decide +kernel)
private abbrev r146 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r138
private theorem ready146 : r146.valid (C28ChordBounds.chord 1329238137067089541494669431227547658)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready138
theorem value146 : Target.{u} 8 1329238137067089541494669431227547658 1329238137531319417436951784910487982 :=
  C26LongNumeric.leaf r146 (by decide) (by decide) ready146 (by decide +kernel) (by decide +kernel)
private def r147 : Rule 8 := ⟨1,36344967696,6,8873282,2,8,[⟨(2,4),563867903760⟩,⟨(2,6),563801057040⟩,⟨(2,7),563805131280⟩,⟨(2,8),589002270480⟩,⟨(4,5),581524795920⟩,⟨(4,6),563266283280⟩,⟨(4,7),563873206800⟩,⟨(4,8),589537044240⟩,⟨(5,6),581587710480⟩,⟨(6,7),582342685200⟩,⟨(7,8),590395748880⟩],[⟨[⟨(2,5),36344967696,2,5⟩],[]⟩,⟨[⟨(5,7),36344967696,5,7⟩,⟨(6,8),36344967696,6,8⟩],[⟨(5,7),(6,8),2,9511093154320⟩]⟩,⟨[⟨(5,8),36344967696,5,8⟩],[]⟩]⟩
private theorem ready147 : r147.valid (C28ChordBounds.chord 1329238137067089541566727025265475586)=true :=
  C28LongCover.complete r147 (C28ChordBounds.chord 1329238137067089541566727025265475586) (by decide +kernel) (C28LongCover.check_sound r147 (by decide +kernel))
theorem value147 : Target.{u} 8 1329238137067089541566727025265475586 1329238137531319417509009378948415918 :=
  C26LongNumeric.leaf r147 (by decide) (by decide) ready147 (by decide +kernel) (by decide +kernel)
private def r148 : Rule 8 := ⟨1,36257875296,6,8873283,3,8,[⟨(1,2),581519485200⟩,⟨(1,4),581517396240⟩,⟨(1,7),582255592800⟩,⟨(2,3),581519512080⟩,⟨(2,8),589002270480⟩,⟨(3,4),581519880720⟩,⟨(3,8),589288314720⟩,⟨(4,8),589537044240⟩,⟨(7,8),590395748880⟩],[⟨[⟨(1,3),36344967696,1,3⟩,⟨(2,4),36344967696,2,4⟩,⟨(3,7),36257875296,4,7⟩],[⟨(1,3),(2,4),2,9304319080720⟩,⟨(1,3),(3,7),1,582564783456⟩,⟨(2,4),(3,7),1,582560064864⟩]⟩,⟨[⟨(1,8),36257875296,6,8⟩,⟨(2,7),36257875296,5,7⟩],[⟨(1,8),(2,7),2,9420912412000⟩]⟩,⟨[⟨(4,7),36344967696,4,7⟩],[]⟩]⟩
private theorem ready148 : r148.valid (C28ChordBounds.chord 1329238137067089541494669431227547714)=true :=
  C28LongCover.complete r148 (C28ChordBounds.chord 1329238137067089541494669431227547714) (by decide +kernel) (C28LongCover.check_sound r148 (by decide +kernel))
theorem value148 : Target.{u} 8 1329238137067089541494669431227547714 1329238137531319417509009378948415982 :=
  C26LongNumeric.leaf r148 (by decide) (by decide) ready148 (by decide +kernel) (by decide +kernel)
private abbrev r149 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r139
private theorem ready149 : r149.valid (C28ChordBounds.chord 1329258419476693193165093378470445058)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready139
theorem value149 : Target.{u} 8 1329258419476693193165093378470445058 1329258419940920707996191341621281262 :=
  C26LongNumeric.leaf r149 (by decide) (by decide) ready149 (by decide +kernel) (by decide +kernel)
private def r150 : Rule 8 := ⟨1,36344967696,6,7754801,1,7,[⟨(1,3),577443739920⟩,⟨(1,4),581517396240⟩,⟨(1,5),577441650960⟩,⟨(1,6),580412336400⟩,⟨(1,7),576938211600⟩,⟨(3,4),581519880720⟩,⟨(3,6),581585621520⟩,⟨(3,7),577559089680⟩,⟨(4,5),581524795920⟩,⟨(5,6),581587710480⟩,⟨(5,7),577561178640⟩,⟨(6,7),582342685200⟩],[⟨[⟨(3,5),36344967696,3,5⟩,⟨(4,6),36344967696,4,6⟩,⟨(4,7),36344967696,4,7⟩],[⟨(3,5),(4,6),2,9305656472080⟩,⟨(3,5),(4,7),2,9241231962640⟩,⟨(4,6),(4,7),1,582581899792⟩]⟩]⟩
private theorem ready150 : r150.valid (C28ChordBounds.chord 1329258419476693193165093928226258946)=true :=
  C28LongCover.complete r150 (C28ChordBounds.chord 1329258419476693193165093928226258946) (by decide +kernel) (C28LongCover.check_sound r150 (by decide +kernel))
theorem value150 : Target.{u} 8 1329258419476693193165093928226258946 1329258419940920707996191891377095150 :=
  C26LongNumeric.leaf r150 (by decide) (by decide) ready150 (by decide +kernel) (by decide +kernel)
private abbrev r151 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r140
private theorem ready151 : r151.valid (C28ChordBounds.chord 1329258419476695554348334813293051906)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready140
theorem value151 : Target.{u} 8 1329258419476695554348334813293051906 1329258419940923069179433326199701998 :=
  C26LongNumeric.leaf r151 (by decide) (by decide) ready151 (by decide +kernel) (by decide +kernel)
private abbrev r152 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r141
private theorem ready152 : r152.valid (C28ChordBounds.chord 1329238137067090722086290148630462466)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready141
theorem value152 : Target.{u} 8 1329238137067090722086290148630462466 1329258419786181744851374309993873894 :=
  C26LongNumeric.leaf r152 (by decide) (by decide) ready152 (by decide +kernel) (by decide +kernel)
private def r153 : Rule 8 := ⟨1,36344967696,5,484657,1,7,[⟨(1,3),581503695120⟩,⟨(1,5),581501606160⟩,⟨(1,6),581583393840⟩,⟨(1,7),582255731760⟩,⟨(3,5),581504152080⟩,⟨(3,6),581585621520⟩,⟨(3,7),582291444240⟩,⟨(5,6),581587710480⟩,⟨(5,7),582326956560⟩,⟨(6,7),582342685200⟩],[]⟩
private theorem ready153 : r153.valid (C28ChordBounds.chord 1329238137067090722086290148630462474)=true :=
  C28LongCover.complete r153 (C28ChordBounds.chord 1329238137067090722086290148630462474) (by decide +kernel) (C28LongCover.check_sound r153 (by decide +kernel))
theorem value153 : Target.{u} 8 1329238137067090722086290148630462474 1329258419786181744851374309993873902 :=
  C26LongNumeric.leaf r153 (by decide) (by decide) ready153 (by decide +kernel) (by decide +kernel)
private abbrev r154 : Rule 8 :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.r142
private theorem ready154 : r154.valid (C28ChordBounds.chord 1329238137067090722095297347885203458)=true :=
  C26Long8Cache2Imported% C28Long8Cache3 Erdos556External.TeamC28Long8.ready142
theorem value154 : Target.{u} 8 1329238137067090722095297347885203458 1329258419786181744860381509248614894 :=
  C26LongNumeric.leaf r154 (by decide) (by decide) ready154 (by decide +kernel) (by decide +kernel)
end Erdos556External.TeamC26Long8
