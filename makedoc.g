##  this creates the documentation, needs: GAPDoc and AutoDoc packages, pdflatex
##  
##  Call this with GAP from within the package directory.
##

if fail = LoadPackage("AutoDoc", ">= 2016.01.21") then
    Error("AutoDoc 2016.01.21 or newer is required");
fi;

AutoDoc(rec(
    scaffold := rec(
        includes := [
            "intro.xml",
            "install.xml",
            "datastrucs.xml",
            "vectors.xml",
            "matrices.xml",
            "linalg.xml",
            "performance.xml",
            "gaplib.xml",
            "examples.xml",
        ],
    ),
));
