"""Build the Rule 110 reader’s guide PDF from its editable source."""

from argparse import ArgumentParser
from pathlib import Path
from xml.sax.saxutils import escape

from reportlab.lib import colors
from reportlab.lib.enums import TA_CENTER
from reportlab.lib.pagesizes import A4
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import (
    BaseDocTemplate, Flowable, Frame, PageBreak, PageTemplate, Paragraph,
    Spacer, Table, TableStyle,
)

parser = ArgumentParser(description=__doc__)
parser.add_argument("output", type=Path, help="Destination PDF path")
parser.add_argument(
    "--fonts-dir", type=Path, default=Path("/System/Library/Fonts/Supplemental"),
    help="Directory containing the Georgia and Arial TrueType fonts",
)
args = parser.parse_args()
font_dir = args.fonts_dir
fonts = {
    "Body": "Georgia.ttf", "Body-Bold": "Georgia Bold.ttf",
    "Body-Italic": "Georgia Italic.ttf", "Body-BoldItalic": "Georgia Bold Italic.ttf",
    "UI": "Arial.ttf", "UI-Bold": "Arial Bold.ttf",
}
for family, file in fonts.items():
    pdfmetrics.registerFont(TTFont(family, str(font_dir / file)))
pdfmetrics.registerFontFamily("Body", normal="Body", bold="Body-Bold",
                              italic="Body-Italic", boldItalic="Body-BoldItalic")
pdfmetrics.registerFontFamily("UI", normal="UI", bold="UI-Bold", italic="UI", boldItalic="UI-Bold")

ink = colors.HexColor("#142b39")
body = colors.HexColor("#293740")
muted = colors.HexColor("#425660")
teal = colors.HexColor("#006559")
light_teal = colors.HexColor("#eaf5f1")
orange = colors.HexColor("#a64921")
light = colors.HexColor("#f3f6f7")
line = colors.HexColor("#dce6e8")
white = colors.white
page_w, page_h = A4
margin = 53
width = page_w - 2 * margin
base = "https://github.com/CheyLoveday/lean-proof-optimisation/blob/main/"
paper = base + "publications/rule110-geometry/"
sair = "https://competition.sair.foundation/competitions/lean-kernel-challenge/leaderboard?problem=ca-rule110"

styles = {
    "title": ParagraphStyle("GuideTitle", fontName="Body-Bold", fontSize=40, leading=46, textColor=ink,
                            spaceAfter=12, keepWithNext=True),
    "deck": ParagraphStyle("Deck", fontName="Body", fontSize=14.2, leading=21.5, textColor=muted,
                           spaceAfter=14),
    "chapter": ParagraphStyle("Chapter", fontName="Body-Bold", fontSize=26.5, leading=32,
                              textColor=ink, spaceAfter=13, keepWithNext=True),
    "kicker": ParagraphStyle("Kicker", fontName="UI-Bold", fontSize=9.6, leading=13,
                             textColor=teal, spaceAfter=5, keepWithNext=True),
    "h2": ParagraphStyle("Heading", fontName="UI-Bold", fontSize=13.0, leading=17.4,
                         textColor=ink, spaceBefore=8, spaceAfter=5, keepWithNext=True),
    "body": ParagraphStyle("Body", fontName="Body", fontSize=11.2, leading=16.8, textColor=body,
                           spaceAfter=9, allowWidows=0, allowOrphans=0),
    "caption": ParagraphStyle("Caption", fontName="UI", fontSize=9.5, leading=13.2, textColor=muted,
                              spaceBefore=4, spaceAfter=9),
    "metric": ParagraphStyle("Metric", fontName="Body-Bold", fontSize=13, leading=18, textColor=teal),
    "table": ParagraphStyle("Cell", fontName="UI", fontSize=10.4, leading=14.3, textColor=body),
    "thead": ParagraphStyle("ColumnLabel", fontName="UI-Bold", fontSize=10.2, leading=14.0, textColor=white),
    "center": ParagraphStyle("Centred", fontName="UI", fontSize=10.4, leading=14.3, textColor=body, alignment=TA_CENTER),
    "formula": ParagraphStyle("Formula", fontName="Body-Bold", fontSize=12.4, leading=19, textColor=ink,
                              alignment=TA_CENTER),
    "nav": ParagraphStyle("Nav", fontName="UI", fontSize=10.2, leading=14, textColor=teal),
}

def para(text, style="body"):
    return Paragraph(text, styles[style])

def link(url, label):
    return f'<link href="{escape(url)}" color="#006559"><u>{escape(label)}</u></link>'

def table(headers, rows, widths, centered=False):
    data = [[para(h, "thead") for h in headers]]
    data += [[para(str(c), "center" if centered else "table") for c in row] for row in rows]
    obj = Table(data, colWidths=widths, repeatRows=1, hAlign="LEFT", spaceBefore=3, spaceAfter=10)
    obj.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, 0), ink),
        ("ROWBACKGROUNDS", (0, 1), (-1, -1), [light, white]),
        ("LINEBELOW", (0, -1), (-1, -1), .65, line),
        ("VALIGN", (0, 0), (-1, -1), "MIDDLE"),
        ("TOPPADDING", (0, 0), (-1, -1), 6),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 6),
        ("LEFTPADDING", (0, 0), (-1, -1), 9),
        ("RIGHTPADDING", (0, 0), (-1, -1), 9),
    ]))
    return obj

def panel(text, style="formula"):
    obj = Table([[para(text, style)]], colWidths=[width],
                hAlign="LEFT", spaceBefore=4, spaceAfter=10)
    obj.setStyle(TableStyle([
        ("BACKGROUND", (0, 0), (-1, -1), light_teal),
        ("LINEBEFORE", (0, 0), (0, -1), 2.5, teal),
        ("TOPPADDING", (0, 0), (-1, -1), 10),
        ("BOTTOMPADDING", (0, 0), (-1, -1), 10),
        ("LEFTPADDING", (0, 0), (-1, -1), 12),
        ("RIGHTPADDING", (0, 0), (-1, -1), 12),
    ]))
    return obj

class Marker(Flowable):
    def __init__(self, key, title):
        Flowable.__init__(self)
        self.key, self.title = key, title
        self.width = self.height = 0

    def draw(self):
        self.canv.bookmarkPage(self.key)
        self.canv.addOutlineEntry(self.title, self.key, level=0)

class CellGrid(Flowable):
    def __init__(self, rows, cols, label, numbered=False):
        Flowable.__init__(self)
        self.rows, self.cols, self.label, self.numbered = rows, cols, label, numbered
        self.width, self.height = width, 34 + len(rows) * 20

    def draw(self):
        c = self.canv
        c.setFillColor(light)
        c.roundRect(0, 0, self.width, self.height, 7, fill=1, stroke=0)
        c.setFont("UI-Bold", 9.5)
        c.setFillColor(ink)
        c.drawString(14, self.height-16, self.label)
        sx, step = 92, 29
        c.setFont("UI", 9)
        for j, lab in enumerate(self.cols):
            c.drawCentredString(sx + j * step + 11, self.height-17, str(lab))
        for i, active in enumerate(self.rows):
            y = self.height - 37 - i * 20
            c.setFillColor(muted)
            c.drawString(14, y+5, f"Step {i}")
            for j, v in enumerate(self.cols):
                on = v in active
                c.setFillColor(teal if on else white)
                c.setStrokeColor(teal if on else line)
                c.roundRect(sx+j*step, y, 22, 16, 2, stroke=1, fill=1)
                if self.numbered:
                    c.setFillColor(white if on else muted)
                    c.drawCentredString(sx+j*step+11, y+4.4, "1" if on else "0")

class ProbabilityBars(Flowable):
    def __init__(self):
        Flowable.__init__(self)
        self.width, self.height = width, 71

    def draw(self):
        c = self.canv
        c.setFillColor(light)
        c.roundRect(0, 0, width, self.height, 7, fill=1, stroke=0)
        x0, span = 150, 265
        for label, amount, shown, y, colour in (
            ("Independent estimate", .305562, "30.6%", 43, teal),
            ("Exact phase count", 2/768, "0.26%", 18, orange),
        ):
            c.setFillColor(ink)
            c.setFont("UI", 10)
            c.drawString(14, y+1, label)
            c.setFillColor(line)
            c.rect(x0, y, span, 10, stroke=0, fill=1)
            c.setFillColor(colour)
            c.rect(x0, y, span * amount / .32, 10, stroke=0, fill=1)
            c.setFillColor(ink)
            c.setFont("UI-Bold", 10)
            c.drawRightString(width-14, y+1, shown)

class ClosedPath(Flowable):
    def __init__(self):
        Flowable.__init__(self)
        self.width, self.height = width, 54

    def draw(self):
        c = self.canv
        c.setFillColor(light_teal)
        c.roundRect(0, 0, self.width, self.height, 7, fill=1, stroke=0)
        nodes = [self.width/2 + (n-1.5)*82 for n in range(4)]
        for i, label in enumerate(("10", "01", "11", "10")):
            x = nodes[i]
            c.setFillColor(white)
            c.setStrokeColor(line)
            c.roundRect(x-16, 11, 32, 24, 4, fill=1, stroke=1)
            c.setFillColor(ink)
            c.setFont("UI-Bold", 11.5)
            c.drawCentredString(x, 19, label)
            if i < 3:
                end = nodes[i+1]-21
                c.setStrokeColor(teal)
                c.setLineWidth(1.25)
                c.line(x+21, 23, end, 23)
                c.line(end-5, 26.4, end, 23)
                c.line(end-5, 19.6, end, 23)
                c.setFillColor(teal)
                c.setFont("UI", 9.5)
                c.drawCentredString(x+41, 32, "1")

story = []
def add(text, style="body"):
    story.append(para(text, style))

def chapter(key, number, title):
    story.append(PageBreak())
    story.append(Marker(key, title))
    add(number, "kicker")
    add(title, "chapter")

def source(*urls_and_labels):
    add(" &nbsp;·&nbsp; ".join(link(url, label) for url, label in urls_and_labels), "caption")

story.append(Marker("rule", "The rule"))
add("A READER’S GUIDE TO THE GEOMETRY OF CAUSALITY", "kicker")
add("Rule 110", "title")
add("How a rule with eight entries governs what can spread, what can disappear, and what can be computed exactly.", "deck")
add("Take a row of zeros and ones. At each step, every cell reads its left neighbour, its own value, and its right neighbour. It uses the same table to choose its next bit. The entire row updates together, so every cell reads the old row.")
add("One rule, eight neighbourhoods", "h2")
story.append(table(
    ["Old bits", "000", "001", "010", "011", "100", "101", "110", "111"],
    [["New centre", 0, 1, 1, 1, 0, 1, 1, 0]],
    [90]+[(width-90)/8]*8, centered=True,
))
add("The middle cell in <b>011</b> stays on. The middle cell in <b>111</b> switches off. Reading the output table from <b>111</b> down to <b>000</b> gives <b>01101110</b>, which is 110 in binary.")
story.append(CellGrid([{3},{2,3},{1,2,3},{0,1,3}], list(range(8)), "Site", numbered=True))
add("A single 1 on an eight-cell ring. At the first step, the cell just to its left sees 001 and turns on. The cell just to its right sees 100 and stays off.", "caption")
add("<b>Two settings matter.</b> The infinite line lets us study how far an influence can travel. A ring joins the last cell back to the first, which lets us study exact return times and ask whether an observed row has a consistent past.")
add("In this guide", "h2")
add('<link href="#causality" color="#006559"><u>Influence and erasure · 2–3</u></link> &nbsp; '
    '<link href="#wave" color="#006559"><u>Travelling patterns · 4</u></link> &nbsp; '
    '<link href="#reverse" color="#006559"><u>Reconstruction · 5–6</u></link> &nbsp; '
    '<link href="#halo" color="#006559"><u>Verified computation · 7–8</u></link>', "nav")

chapter("causality", "02  /  CAUSALITY", "Influence has a direction")
add("Fix one future cell and ask which starting cells could affect it. Because one update reads immediate neighbours, after three steps the furthest candidates appear to be three cells to either side. That estimate follows from the size of the neighbourhood alone.")
add("The rule table gives a tighter answer. At position zero after three steps, the possible sources extend <b>two cells left and three cells right</b>.")
story.append(table(
    ["Steps elapsed", "Possible starting positions for the output at site 0"],
    [[0,"0"],[1,"−1 through +1"],[2,"−2 through +2"],[3,"−2 through +3"],
     [6,"−4 through +6"],[9,"−6 through +9"]],
    [114, width-114],
))
add("After <i>t</i> steps, the left radius is two thirds of <i>t</i>, rounded up. The right radius is <i>t</i>. The bound is <b>sharp</b> on the infinite line. For each endpoint, some starting row has an output at the chosen site that changes when that endpoint alone is flipped.")
add("Why the third rightward move fails", "h2")
add("A flip moving right enters the next update as the left neighbour. The table gives <b>1 for 011</b> and <b>0 for 111</b>. Changing the left bit affects the answer only when the other two bits are 1.")
add("For the first two rightward moves to succeed, this requirement forces three unaffected cells ahead of the change to be 1 in an intermediate row. Their next update makes the middle one 0, because 111 gives 0. The third move needs that bit to be 1. This eliminates the most distant left input from a three-step calculation. Applying the same argument in successive three-step blocks gives the general bound.")
story.append(panel("<b>Looking back from an output</b> reaches farther right.<br/><b>Looking forward from an input</b> reaches farther left.", "body"))
add("These are two views of the same relationship. The bound describes possible influence. Which sites actually change depends on the surrounding bits.")
source((base+"theorems/rule110/README.md#sharp-causal-cone","Sharp causal cone and proof"))

chapter("erasure", "03  /  INFORMATION LOSS", "A change can spread and still vanish")
add("Take two identical starting rows and flip one bit in one of them. Run both rows under the rule and compare each pair of future rows. The difference can move or split, and we can record exactly where it remains visible.")
add("On the infinite line, <b>at least one difference survives step one and step two</b>, on every starting background. A reader given the two complete rows at either time can still tell them apart.")
add("Why 512 finite checks cover an infinite row", "h2")
add("After two updates, only the five output sites within two places of the original flip could differ. Together those five sites depend on nine starting cells. There are exactly 512 possible assignments of zeros and ones to those nine cells. The proof checks the five relevant outputs for every assignment. All the cells outside that window are too far away to affect this comparison.")
add("The guarantee ends at step three", "h2")
add("The paper gives two starting rows with a single difference at site eight. Their differences evolve as follows.")
story.append(CellGrid([{8},{7,8},{6,7,8},set()], list(range(5,11)), "Site"))
add("Coloured squares show sites where the two rows differ. By step three the complete rows are equal.", "caption")
add("At step two the difference occupies three cells. One step later it is gone. From then on both rows evolve identically, because identical inputs always give identical outputs.")
story.append(panel("After the rows meet, the entire present row has lost the ability to distinguish those two pasts.", "body"))
add("Starting with two changed bits gives a different result. The paper includes a pair that coalesces after one step. The two-step survival theorem depends on the initial change being a single bit.")
source((paper+"SUPPLEMENT.md#dynamics-and-reconstruction","Defect-memory theorem and extinction example"))

chapter("wave", "04  /  COHERENT MOTION", "When a defect travels around a ring")
add("Fill a ring with repeated copies of <b>1110</b> and flip its bit at site zero. Compare its evolution with the untouched background. The sites where they differ form the <b>defect</b>.")
story.append(CellGrid(
    [{0},{-1,1},{-1,1,2},{-2,-1,2},{-3,-2,-1,1,3},{1,3,4}],
    list(range(-3,6)), "Site"
))
add("Positions use signed indices around site zero. The step-five defect is the step-two defect shifted two sites right. The background shifts with it.", "caption")
add("For a ring with width <i>N</i> divisible by four and at least 12, the initial transient lasts exactly two steps. The row at step two then has this property.")
story.append(panel("Three updates give the same row as a two-cell shift to the right."))
add("Why this gives the first return", "h2")
add("<b>First, the temporal phase must return.</b> The three rows at steps two, three, and four contain respectively two, three, and one cyclic occurrences of 00. Shifting a row preserves this count. A return must therefore take a multiple of three steps.")
add("<b>Then the position must return.</b> Each of the three phases has a unique short run of zeros that marks its location. Each block of three steps shifts that marker by two cells. The first return takes <i>N</i>/2 blocks, for a least period of <b>3<i>N</i>/2 steps</b>.")
add("On a 256-cell ring, the first return to step two is at step 386, exactly 384 steps later. Widths four and eight have their own exact cycles.")
add("The paper also numbers the three phases and all their spatial shifts together. At width 256 this gives 768 states. In that coordinate, one time step adds 2 and a one-cell shift to the right adds 3, with labels wrapping around at 768.")
source((base+"theorems/rule110/RING-WIDTHS.md","Ring-width proof and small-ring exceptions"))

chapter("reverse", "05  /  RECONSTRUCTION", "How many pasts fit one observation?")
add("Suppose you see a row after one update. How many different starting rows could have produced it? On a three-cell ring all eight possible starts can be checked directly.")
story.append(table(
    ["Observed output","Starting rows that produce it","Count"],
    [["000","000, 111",2],["011","001",1],["101","100",1],["110","010",1],
     ["111","011, 101, 110",3],["001, 010, or 100","None for each output",0]],
    [141, width-205, 64],
))
add("All three situations occur. An output can determine its past uniquely, leave several possible pasts, or be impossible.")
add("A four-state counting method", "h2")
add("Adjacent neighbourhoods share two bits. If one neighbourhood is <i>a b c</i>, the next is <i>b c d</i>. So a reconstruction can carry just that shared pair from site to site. There are four pairs, and each allowed move emits the bit specified by the rule.")
story.append(ClosedPath())
add("This closed path spells 111, with each arrow emitting 1. It reconstructs the starting row 011 on the three-cell ring.", "caption")
add("On a ring, the last pair must match the first pair so the bits agree across the join. Starting at a fixed site, each compatible past gives one closed path. In the formal calculation, multiplying small matrices combines successive moves. Adding the diagonal entries counts just the paths that end where they started.")
add("The join rules out genuine false positives. At width eight, 206 output rows pass a test that rules out the forbidden pattern 01010, while only <b>154</b> have a cyclic predecessor. The row 00000001 passes an open-ended test at every cut. A different past can fit each open test, and no single past fits the whole ring.")
source((paper+"SUPPLEMENT.md#dynamics-and-reconstruction","Cyclic predecessor proof and image counts"))

chapter("statistics", "06  /  STATISTICS", "What the counts tell us")
add("Nearly correct pasts", "h2")
add("The impossible target 00000001 on an eight-cell ring has exactly four possible starts whose outputs miss it by one bit. This suggests a softer version of reconstruction. Give exact matches weight 1, one-bit mismatches weight <i>u</i>, two-bit mismatches weight <i>u</i><super>2</super>, and so on. Choose <i>u</i> between zero and one.")
add("At <i>u</i> = 0, the weighted sum counts only exact predecessors. At <i>u</i> = 1, all starts count equally. In between, the same four-state method counts exact and approximate matches with different weights. The mismatch count plays the role of energy in a finite statistical-mechanics model.")
add("Which outputs are possible, and how likely are they?", "h2")
add("Choose a 256-bit starting row uniformly at random and apply the rule once. Only about <b>one in 738,000</b> of all 256-bit rows can appear as an output. Some possible outputs have many more predecessors than others, so they occur more often.")
add("A second calculation asks how often two independently sampled inputs end at the same output. That is a <b>collision</b>. The collision entropy is approximately <b>217.97 bits</b>. For a uniform 256-bit output it would be 256 bits. The smaller number reflects the greater chance of a match. Counting possible outputs and counting pairs of inputs that collide measure different things.")
add("Are neighbouring cells active independently?", "h2")
add("Now sample uniformly from the 768 travelling-wave phases. Read two neighbouring cells at two successive times. Each of the four positions is 1 in 571 of the phases. Treating the positions as independent would predict about 30.6% of the squares to be all 1s. The exact count is two, about 0.26%.")
story.append(ProbabilityBars())
add("Both bars represent the chance that all four entries are 1, on a common scale.", "caption")
add("The local table explains the difference. For two neighbouring 1s to stay on together, both outside neighbours must be 0. The starting window must be 0110. That window is rare in the travelling pattern even though individual 1s are common.")
source((paper+"SUPPLEMENT.md#one-step-statistics","Exact statistics and how to reproduce them"))

chapter("halo", "07  /  VERIFIED COMPUTATION", "How Halo Four computes four steps")
add("The competition fixes a 256-cell ring. An input supplies a seed that determines the starting row and a depth that tells the program how many updates to apply. The program must return the exact final row. Lean is software that checks whether the formal proof establishes that claim for every encoded input.")
add("Halo Four packs the row into one large integer, reserving five bits per cell. This gives each cell a base-32 slot and lets integer arithmetic work across many slots together. The ordering makes the neighbours available at known offsets, including at the ring boundary.")
add("The direct schedule restores the standard packed form after each step. Halo Four’s proof establishes that for the middle steps, a controlled intermediate representation preserves everything the next update needs.")
story.append(table(
    ["Stage","What the block does"],
    [["First update","Enter a guarded representation"],
     ["Second update","Evolve the row in the guarded form"],
     ["Third update","Evolve it once more in the guarded form"],
     ["Fourth update","Restore the standard packed row"]],
    [132,width-132],
))
add("A worked digit", "h2")
add("The guarded digits are 5 for 0 and 4 for 1. This narrow range makes carries and borrows predictable. For the neighbourhood 011, the entry calculation gives 0 + 3 + 3 + 21 = 27. Shifting that binary value right by two places gives 6. A mask keeps the selected bits, yielding 4, the guarded digit for 1. The proof extends this arithmetic across all the relevant slots and handles the bits that wrap around the ring.")
add("What Lean checks", "h2")
story.append(panel("On every encoded row, one Halo Four block gives the same packed result as four ordinary updates.", "body"))
add("Each block ends in the form the next block expects. At a depth of 11, the program uses two four-step blocks, a two-step remainder, and a one-step remainder. The universal Lean theorem connects the complete executable, including its initialisation and final decoding, to the locked specification. The public verification record describes the Lean 4.33.1 build and bundled checker run.")
source((paper+"SUPPLEMENT.md#halo-four-and-the-locked-specification","Proof map"),
       (paper+"VERIFICATION.md","Public verification record"))

chapter("results", "08  /  EVIDENCE AND READING", "What the measurements establish")
add("The Lean theorem establishes the answer the implementation returns. Instruction counts measure the cost of obtaining it under a particular evaluator and workload.")
add("The historical matched panel used six seeded inputs, two repeats per input, and three versions of the computation. Those versions were a moving-frame baseline, Halo Four, and an identical copy of Halo Four used to observe measurement variation. Together they gave 36 observations.")
story.append(table(
    ["Evolution depth","Mean instruction count versus the moving-frame baseline"],
    [["2 updates","3.37% higher"],["4 updates","2.81% lower"],["8 updates","7.21% lower"]],
    [130,width-130],
))
add("The four-step block first runs at depth four. The deeper cases in this panel used fewer instructions. Since the selected seeds change across depths, these percentages describe the measured panel.")
add("On the organisers’ extended Rule 110 leaderboard, the exact Halo Four submission placed <b>third of 60</b>, with 47,059,672 scored instructions over 16 cases. The leaderboard and the local panel used separate workloads and measurement protocols.")
add("What connects the results", "h2")
add("Predicting a cell requires only its causal interval. Describing the travelling pattern requires its phase and position. Counting possible pasts requires shared pairs and agreement at the join. Computing four steps efficiently requires enough information to carry an exact intermediate representation from one update to the next. In each problem, identifying the information that suffices gives a more precise answer.")
add("Further reading", "h2")
story.append(table(
    ["If you want to …","Open"],
    [
        ["Read the formal article",link(paper+"manuscript.pdf","The Geometry of Causality (PDF)")],
        ["Trace the proofs and reproduce the results",link(paper+"README.md#start-here","Paper landing page and evidence routes")],
        ["Inspect the experiment and the official score",
         link(base+"case-studies/rule110/README.md","Rule 110 case study")+" · "+link(sair,"SAIR leaderboard")],
    ],
    [215,width-215],
))

def draw_page(canvas, doc):
    canvas.setTitle("Rule 110 | A reader’s guide to the geometry of causality")
    canvas.setSubject("A plain-English guide to Rule 110, its mathematics, and Halo Four")
    canvas.setFillColor(teal)
    canvas.rect(margin, page_h-34, 30, 2.4, stroke=0, fill=1)
    canvas.setFillColor(line)
    canvas.rect(margin+36, page_h-33.8, width-36, .65, stroke=0, fill=1)
    canvas.setStrokeColor(line)
    canvas.line(margin, 43, page_w-margin, 43)
    canvas.setFont("UI", 9.5)
    canvas.setFillColor(muted)
    canvas.drawString(margin, 27, "Rule 110  /  Reader’s guide")
    canvas.drawRightString(page_w-margin, 27, f"{doc.page} / 8")

doc = BaseDocTemplate(str(args.output), pagesize=A4, allowSplitting=1, title="Rule 110")
frame = Frame(margin, 55, width, page_h-106, leftPadding=0, rightPadding=0, topPadding=0, bottomPadding=0)
doc.addPageTemplates(PageTemplate(id="Guide", frames=[frame], onPage=draw_page))
doc.build(story)
