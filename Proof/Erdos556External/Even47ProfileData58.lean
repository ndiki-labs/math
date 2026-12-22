module
import all Erdos556External.Even47ProfileWitness
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini. Private profile certificate for the half-length 58. -/
namespace Erdos556External.Even47ProfileData58

open Erdos556External.Even47Numerics
open Erdos556External.Even47ProfileWitness
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

private def values (s : Nat) : Nat :=
  if s<231 then
    if s<115 then
      if s<57 then
        if s<28 then
          if s<14 then
            if s<7 then
              if s<3 then
                if s<1 then
                  0
                else
                  0+1*(s-1)
              else
                if s<5 then
                  3+3*(s-3)
                else
                  10+5*(s-5)
            else
              if s<10 then
                if s<8 then
                  21
                else
                  28+8*(s-8)
              else
                if s<12 then
                  45+10*(s-10)
                else
                  66+12*(s-12)
          else
            if s<21 then
              if s<17 then
                if s<15 then
                  91
                else
                  105+15*(s-15)
              else
                if s<19 then
                  136+17*(s-17)
                else
                  171+19*(s-19)
            else
              if s<24 then
                if s<22 then
                  210
                else
                  231+22*(s-22)
              else
                if s<26 then
                  276+24*(s-24)
                else
                  325+26*(s-26)
        else
          if s<42 then
            if s<35 then
              if s<31 then
                if s<29 then
                  378
                else
                  406+29*(s-29)
              else
                if s<33 then
                  465+31*(s-31)
                else
                  528+33*(s-33)
            else
              if s<38 then
                if s<36 then
                  595
                else
                  630+36*(s-36)
              else
                if s<40 then
                  703+38*(s-38)
                else
                  780+40*(s-40)
          else
            if s<49 then
              if s<45 then
                if s<43 then
                  861
                else
                  903+43*(s-43)
              else
                if s<47 then
                  990+45*(s-45)
                else
                  1081+47*(s-47)
            else
              if s<53 then
                if s<51 then
                  1176+49*(s-49)
                else
                  1275+51*(s-51)
              else
                if s<55 then
                  1378+53*(s-53)
                else
                  1485+55*(s-55)
      else
        if s<86 then
          if s<71 then
            if s<64 then
              if s<60 then
                if s<58 then
                  1596
                else
                  1653+58*(s-58)
              else
                if s<62 then
                  1770+60*(s-60)
                else
                  1891+62*(s-62)
            else
              if s<67 then
                if s<65 then
                  2016
                else
                  2080+65*(s-65)
              else
                if s<69 then
                  2211+67*(s-67)
                else
                  2346+69*(s-69)
          else
            if s<78 then
              if s<74 then
                if s<72 then
                  2485
                else
                  2556+72*(s-72)
              else
                if s<76 then
                  2701+74*(s-74)
                else
                  2850+76*(s-76)
            else
              if s<82 then
                if s<80 then
                  3003+78*(s-78)
                else
                  3160+80*(s-80)
              else
                if s<84 then
                  3321+82*(s-82)
                else
                  3486+84*(s-84)
        else
          if s<100 then
            if s<93 then
              if s<89 then
                if s<87 then
                  3655
                else
                  3741+87*(s-87)
              else
                if s<91 then
                  3916+89*(s-89)
                else
                  4095+91*(s-91)
            else
              if s<96 then
                if s<94 then
                  4278
                else
                  4371+94*(s-94)
              else
                if s<98 then
                  4560+96*(s-96)
                else
                  4753+98*(s-98)
          else
            if s<107 then
              if s<103 then
                if s<101 then
                  4950
                else
                  5050+101*(s-101)
              else
                if s<105 then
                  5253+103*(s-103)
                else
                  5460+105*(s-105)
            else
              if s<111 then
                if s<109 then
                  5671+107*(s-107)
                else
                  5886+109*(s-109)
              else
                if s<113 then
                  6105+111*(s-111)
                else
                  6328+113*(s-113)
    else
      if s<173 then
        if s<144 then
          if s<129 then
            if s<122 then
              if s<118 then
                if s<116 then
                  6555
                else
                  6556+2*(s-116)
              else
                if s<120 then
                  6561+4*(s-118)
                else
                  6570+6*(s-120)
            else
              if s<125 then
                if s<123 then
                  6583
                else
                  6591+9*(s-123)
              else
                if s<127 then
                  6610+11*(s-125)
                else
                  6633+13*(s-127)
          else
            if s<136 then
              if s<132 then
                if s<130 then
                  6660
                else
                  6675+16*(s-130)
              else
                if s<134 then
                  6708+18*(s-132)
                else
                  6745+20*(s-134)
            else
              if s<140 then
                if s<138 then
                  6786+22*(s-136)
                else
                  6831+24*(s-138)
              else
                if s<142 then
                  6880+26*(s-140)
                else
                  6933+28*(s-142)
        else
          if s<158 then
            if s<151 then
              if s<147 then
                if s<145 then
                  6990
                else
                  7020+31*(s-145)
              else
                if s<149 then
                  7083+33*(s-147)
                else
                  7150+35*(s-149)
            else
              if s<154 then
                if s<152 then
                  7221
                else
                  7258+38*(s-152)
              else
                if s<156 then
                  7335+40*(s-154)
                else
                  7416+42*(s-156)
          else
            if s<165 then
              if s<161 then
                if s<159 then
                  7501
                else
                  7545+45*(s-159)
              else
                if s<163 then
                  7636+47*(s-161)
                else
                  7731+49*(s-163)
            else
              if s<169 then
                if s<167 then
                  7830+51*(s-165)
                else
                  7933+53*(s-167)
              else
                if s<171 then
                  8040+55*(s-169)
                else
                  8151+57*(s-171)
      else
        if s<202 then
          if s<187 then
            if s<180 then
              if s<176 then
                if s<174 then
                  8266
                else
                  8325+60*(s-174)
              else
                if s<178 then
                  8446+62*(s-176)
                else
                  8571+64*(s-178)
            else
              if s<183 then
                if s<181 then
                  8700
                else
                  8766+67*(s-181)
              else
                if s<185 then
                  8901+69*(s-183)
                else
                  9040+71*(s-185)
          else
            if s<194 then
              if s<190 then
                if s<188 then
                  9183
                else
                  9256+74*(s-188)
              else
                if s<192 then
                  9405+76*(s-190)
                else
                  9558+78*(s-192)
            else
              if s<198 then
                if s<196 then
                  9715+80*(s-194)
                else
                  9876+82*(s-196)
              else
                if s<200 then
                  10041+84*(s-198)
                else
                  10210+86*(s-200)
        else
          if s<216 then
            if s<209 then
              if s<205 then
                if s<203 then
                  10383
                else
                  10471+89*(s-203)
              else
                if s<207 then
                  10650+91*(s-205)
                else
                  10833+93*(s-207)
            else
              if s<212 then
                if s<210 then
                  11020
                else
                  11115+96*(s-210)
              else
                if s<214 then
                  11308+98*(s-212)
                else
                  11505+100*(s-214)
          else
            if s<223 then
              if s<219 then
                if s<217 then
                  11706
                else
                  11808+103*(s-217)
              else
                if s<221 then
                  12015+105*(s-219)
                else
                  12226+107*(s-221)
            else
              if s<227 then
                if s<225 then
                  12441+109*(s-223)
                else
                  12660+111*(s-225)
              else
                if s<229 then
                  12883+113*(s-227)
                else
                  13110+115*(s-229)
  else
    if s<346 then
      if s<288 then
        if s<259 then
          if s<245 then
            if s<238 then
              if s<234 then
                if s<232 then
                  13461
                else
                  13524+64*(s-232)
              else
                if s<236 then
                  13652+64*(s-234)
                else
                  13780+65*(s-236)
            else
              if s<241 then
                13910+65*(s-238)
              else
                14106+66*(s-241)
          else
            if s<252 then
              if s<248 then
                14371+67*(s-245)
              else
                14572+68*(s-248)
            else
              if s<255 then
                14844+69*(s-252)
              else
                if s<257 then
                  15051+69*(s-255)
                else
                  15190+70*(s-257)
        else
          if s<273 then
            if s<266 then
              if s<262 then
                if s<260 then
                  15330
                else
                  15400+71*(s-260)
              else
                if s<264 then
                  15542+71*(s-262)
                else
                  15684+72*(s-264)
            else
              if s<269 then
                15828+72*(s-266)
              else
                16045+73*(s-269)
          else
            if s<280 then
              if s<276 then
                16338+74*(s-273)
              else
                16560+75*(s-276)
            else
              if s<284 then
                16860+76*(s-280)
              else
                17164+77*(s-284)
      else
        if s<317 then
          if s<302 then
            if s<295 then
              if s<291 then
                17472+78*(s-288)
              else
                if s<293 then
                  17706+78*(s-291)
                else
                  17863+79*(s-293)
            else
              if s<298 then
                if s<296 then
                  18021
                else
                  18100+80*(s-296)
              else
                if s<300 then
                  18260+80*(s-298)
                else
                  18420+81*(s-300)
          else
            if s<309 then
              if s<305 then
                18582+81*(s-302)
              else
                18826+82*(s-305)
            else
              if s<313 then
                19155+83*(s-309)
              else
                19488+84*(s-313)
        else
          if s<331 then
            if s<324 then
              if s<320 then
                19825+85*(s-317)
              else
                20080+86*(s-320)
            else
              if s<327 then
                20424+87*(s-324)
              else
                if s<329 then
                  20685+87*(s-327)
                else
                  20860+88*(s-329)
          else
            if s<338 then
              if s<334 then
                if s<332 then
                  21036
                else
                  21124+89*(s-332)
              else
                if s<336 then
                  21302+89*(s-334)
                else
                  21480+90*(s-336)
            else
              if s<342 then
                if s<340 then
                  21660+90*(s-338)
                else
                  21840+91*(s-340)
              else
                if s<344 then
                  22022+91*(s-342)
                else
                  22204+92*(s-344)
    else
      if s<404 then
        if s<375 then
          if s<360 then
            if s<353 then
              if s<349 then
                22388+92*(s-346)
              else
                22665+93*(s-349)
            else
              if s<356 then
                23038+94*(s-353)
              else
                23320+95*(s-356)
          else
            if s<367 then
              if s<363 then
                23700+96*(s-360)
              else
                if s<365 then
                  23988+96*(s-363)
                else
                  24181+97*(s-365)
            else
              if s<371 then
                if s<369 then
                  24375+97*(s-367)
                else
                  24570+98*(s-369)
              else
                if s<373 then
                  24766+98*(s-371)
                else
                  24963+99*(s-373)
        else
          if s<389 then
            if s<382 then
              if s<378 then
                if s<376 then
                  25161
                else
                  25260+100*(s-376)
              else
                if s<380 then
                  25460+100*(s-378)
                else
                  25660+101*(s-380)
            else
              if s<385 then
                25862+101*(s-382)
              else
                26166+102*(s-385)
          else
            if s<396 then
              if s<392 then
                26575+103*(s-389)
              else
                26884+104*(s-392)
            else
              if s<400 then
                27300+105*(s-396)
              else
                27720+106*(s-400)
      else
        if s<433 then
          if s<418 then
            if s<411 then
              if s<407 then
                28144+107*(s-404)
              else
                if s<409 then
                  28465+107*(s-407)
                else
                  28680+108*(s-409)
            else
              if s<414 then
                if s<412 then
                  28896
                else
                  29004+109*(s-412)
              else
                if s<416 then
                  29222+109*(s-414)
                else
                  29440+110*(s-416)
          else
            if s<425 then
              if s<421 then
                29660+110*(s-418)
              else
                29991+111*(s-421)
            else
              if s<429 then
                30436+112*(s-425)
              else
                30885+113*(s-429)
        else
          if s<447 then
            if s<440 then
              if s<436 then
                31338+114*(s-433)
              else
                31680+115*(s-436)
            else
              if s<443 then
                32140+116*(s-440)
              else
                if s<445 then
                  32488+116*(s-443)
                else
                  32721+117*(s-445)
          else
            if s<454 then
              if s<450 then
                if s<448 then
                  32955
                else
                  33072+118*(s-448)
              else
                if s<452 then
                  33308+118*(s-450)
                else
                  33544+119*(s-452)
            else
              if s<458 then
                if s<456 then
                  33782+119*(s-454)
                else
                  34020+120*(s-456)
              else
                if s<460 then
                  34260+120*(s-458)
                else
                  34500+121*(s-460)

private theorem slice_0 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 0=true := by decide +kernel

private theorem slice_1 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 1=true := by decide +kernel

private theorem slice_2 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 2=true := by decide +kernel

private theorem slice_3 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 3=true := by decide +kernel

private theorem slice_4 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 4=true := by decide +kernel

private theorem slice_5 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 5=true := by decide +kernel

private theorem slice_6 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 6=true := by decide +kernel

private theorem slice_7 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 7=true := by decide +kernel

private theorem slice_8 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 8=true := by decide +kernel

private theorem slice_9 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 9=true := by decide +kernel

private theorem slice_10 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 10=true := by decide +kernel

private theorem slice_11 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 11=true := by decide +kernel

private theorem slice_12 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 12=true := by decide +kernel

private theorem slice_13 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 13=true := by decide +kernel

private theorem slice_14 :
    FiniteBooleanRows.slice 462 32 (row 58 values) 14=true := by decide +kernel

private theorem rows : (List.range (order 58+1)).all (row 58 values)=true := by
  apply FiniteBooleanRows.of_slices (width := 32) (by decide)
  intro i within
  change i<15 at within
  have possible : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
  rcases possible with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14

theorem profile : Nonempty (Profile 58) :=
  profile_from_rows 58 values rows (by decide +kernel)

#print axioms profile

end Erdos556External.Even47ProfileData58
